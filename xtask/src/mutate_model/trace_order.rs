//! Lightweight Apalache-free check verifying that every `.qnt` mutant diverges at a unique `(action, item)`
//! regardless of filesystem trace-reading order (`cargo xtask check-mutant-trace-order`).

mod harness;
mod shim;

use std::{
  collections::BTreeSet,
  env,
  ffi::OsString,
  fs,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
  sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex,
  },
  thread,
  time::{Duration, Instant},
};

use fraktory_tool_decision::mutate_model::{
  judge,
  trace_order::{aggregate_counts, decide_verdicts, TraceOrderInput, TraceOrderVerdict},
  Mbt, MbtVerdict,
};

use super::{
  apply_replacement, changes::select as select_changed_definitions, check::copy_qnt_tree, discover_mutant_definitions,
  load_definition, read, report_error, run_tool, write_mutant, Definition, Mutant, Scratch, Stop,
};
use crate::quint_lean::repository_root;
use harness::{
  build_test_binary, classify_trace_run, discover_single_test_fn, resolve_real_quint, run_tool_with_timeout,
  verify_process_and_summary, verify_replay_health, ReplayHealth,
};
use shim::{ENV_MARKER, ENV_MODE, ENV_OUT_DIR, ENV_REAL_QUINT, ENV_TRACE_FILE, MODE_CAPTURE, MODE_REPLAY};

const USAGE: &str = "使い方: cargo xtask check-mutant-trace-order [--jobs <1..=16>] [--all | --changes <event> [<base>] | <変異の定義の JSON>...]";
const DEFAULT_JOBS: usize = 4;
const MAX_JOBS: usize = 16;
const CAPTURE_TIMEOUT: Duration = Duration::from_secs(120);
const REPLAY_TIMEOUT: Duration = Duration::from_secs(60);

pub(crate) use shim::run_quint_trace_shim;

enum TargetMode {
  All,
  Changes { event: String, base: String },
  Explicit(Vec<String>),
}

/// Runs `cargo xtask check-mutant-trace-order`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let (jobs, mode) = match parse_cli_args(args) {
    | Ok(parsed) => parsed,
    | Err(message) => {
      eprintln!("{message}");
      eprintln!("{USAGE}");
      return ExitCode::from(2);
    },
  };
  let root = match repository_root() {
    | Ok(root) => root,
    | Err(message) => {
      eprintln!("{message}");
      return ExitCode::FAILURE;
    },
  };
  let definitions = match resolve_definitions(&root, mode) {
    | Ok(defs) => defs,
    | Err(error) => return report_error(error),
  };
  if definitions.is_empty() {
    println!("check-mutant-trace-order: 対象の変異定義なし（スキップ）");
    return ExitCode::SUCCESS;
  }
  let started = Instant::now();
  for definition_path in &definitions {
    let def_started = Instant::now();
    match check_definition(&root, definition_path, jobs) {
      | Ok(true) => {
        println!("check-mutant-trace-order: OK {definition_path}（{:.1}s）", def_started.elapsed().as_secs_f64());
      },
      | Ok(false) => {
        eprintln!("check-mutant-trace-order: FAIL {definition_path}（{:.1}s）", def_started.elapsed().as_secs_f64());
        return ExitCode::FAILURE;
      },
      | Err(error) => return report_error(error),
    }
  }
  println!(
    "check-mutant-trace-order: 全 {} 定義が読込順一意（{:.1}s）",
    definitions.len(),
    started.elapsed().as_secs_f64()
  );
  ExitCode::SUCCESS
}

fn parse_cli_args(args: &[String]) -> Result<(usize, TargetMode), String> {
  let mut jobs = DEFAULT_JOBS;
  let mut index = 0;
  while index < args.len() && args[index] == "--jobs" {
    let Some(raw) = args.get(index + 1) else {
      return Err("--jobs に値がない".to_owned());
    };
    let parsed: usize = raw.parse().map_err(|_| format!("--jobs が正の整数でない: {raw:?}"))?;
    if parsed == 0 || parsed > MAX_JOBS {
      return Err(format!("--jobs は 1..={MAX_JOBS} の範囲で指定してください: {parsed}"));
    }
    jobs = parsed;
    index += 2;
  }
  let rest = &args[index..];
  if rest.is_empty() || rest == ["--all"] {
    return Ok((jobs, TargetMode::All));
  }
  if rest[0] == "--changes" {
    let event = rest.get(1).filter(|e| !e.is_empty()).ok_or_else(|| "--changes にはイベント名が必要".to_owned())?;
    let base = rest.get(2).cloned().unwrap_or_default();
    if rest.len() > 3 {
      return Err("--changes の引数が多すぎる".to_owned());
    }
    return Ok((jobs, TargetMode::Changes { event: event.clone(), base }));
  }
  if rest.iter().any(|arg| arg.starts_with('-')) {
    return Err(format!("不明なオプション: {}", rest.join(" ")));
  }
  Ok((jobs, TargetMode::Explicit(rest.to_vec())))
}

fn resolve_definitions(root: &Path, mode: TargetMode) -> Result<Vec<String>, Stop> {
  match mode {
    | TargetMode::All => discover_mutant_definitions(root),
    | TargetMode::Explicit(paths) => Ok(paths),
    | TargetMode::Changes { event, base } => {
      // Lightweight trace-order checks run diff-selected definitions on both `pull_request` and `merge_group`
      // without changing `mutate_model::changes::decide`'s Apalache-suite policy for `mutate-model-changes`.
      let diff_event = if event == "merge_group" { "pull_request" } else { event.as_str() };
      let raw = select_changed_definitions(diff_event, &base)?;
      let selected = raw
        .split(|&byte| byte == 0)
        .filter(|slice| !slice.is_empty())
        .map(|slice| String::from_utf8_lossy(slice).into_owned())
        .collect();
      Ok(selected)
    },
  }
}

struct ShimEnv {
  _bin_scratch: Scratch,
  shim_path: OsString,
  real_quint: PathBuf,
}

impl ShimEnv {
  fn create() -> Result<Self, Stop> {
    let real_quint = resolve_real_quint()?;
    let xtask_exe = env::current_exe().map_err(|error| Stop::Tool(format!("current_exe: {error}")))?;
    let bin_scratch = Scratch::new("fraktory-trace-shim-bin-")?;
    let shim_file = bin_scratch.0.join("quint");
    let escaped_exe = xtask_exe.display().to_string().replace('\'', "'\\''");
    let script = format!("#!/bin/sh\nexec '{escaped_exe}' _quint-trace-shim \"$@\"\n");
    fs::write(&shim_file, script).map_err(|error| Stop::Tool(format!("{}: {error}", shim_file.display())))?;
    #[cfg(unix)]
    {
      use std::os::unix::fs::PermissionsExt;
      // Each definition writes its shim before the replay workers start, and they end before the next definition.
      #[allow(clippy::disallowed_methods)]
      fs::set_permissions(&shim_file, fs::Permissions::from_mode(0o700))
        .map_err(|error| Stop::Tool(format!("{}: {error}", shim_file.display())))?;
    }
    let existing_path = env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![bin_scratch.0.clone()];
    paths.extend(env::split_paths(&existing_path));
    let shim_path = env::join_paths(paths).map_err(|error| Stop::Tool(format!("PATH 組み立て失敗: {error}")))?;
    Ok(Self { _bin_scratch: bin_scratch, shim_path, real_quint })
  }
}

fn capture_traces(
  shim: &ShimEnv,
  test_bin: &Path,
  test_fn: &str,
  work_dir: &Path,
  expect_pass: bool,
) -> Result<(Scratch, Vec<PathBuf>), Stop> {
  let capture_scratch = Scratch::new("fraktory-trace-capture-")?;
  let out_dir = capture_scratch.0.join("traces");
  let marker_path = capture_scratch.0.join("marker.txt");
  let ran = run_tool_with_timeout(
    Command::new(test_bin)
      .args(["--exact", test_fn, "--test-threads=1"])
      .current_dir(work_dir)
      .env("PATH", &shim.shim_path)
      .env("QUINT_VERBOSE", "1")
      .env(ENV_MODE, MODE_CAPTURE)
      .env(ENV_REAL_QUINT, &shim.real_quint)
      .env(ENV_OUT_DIR, &out_dir)
      .env(ENV_MARKER, &marker_path),
    CAPTURE_TIMEOUT,
  )?;

  match verify_process_and_summary(&ran) {
    | ReplayHealth::Passed => {},
    | ReplayHealth::FailedCleanly if !expect_pass => {},
    | ReplayHealth::FailedCleanly => {
      return Err(Stop::Tool(format!(
        "未変異モデルの MBT 採取実行が失敗した（終了コード {:?}）:\n{}\n{}",
        ran.code, ran.stdout, ran.stderr
      )));
    },
    | ReplayHealth::Unhealthy(reason) => {
      return Err(Stop::Tool(format!(
        "トレース採取の実行健全性検証に失敗した（{test_fn}）: {reason}\nstdout:\n{}\nstderr:\n{}",
        ran.stdout, ran.stderr
      )));
    },
  }

  let marker_text = fs::read_to_string(&marker_path).unwrap_or_default();
  let marker_lines: Vec<&str> = marker_text.lines().map(str::trim).filter(|l| !l.is_empty()).collect();
  let expected_count: usize = match marker_lines.as_slice() {
    | [single] => single
      .strip_prefix("capture:")
      .and_then(|n| n.parse::<usize>().ok())
      .filter(|&n| n > 0)
      .ok_or_else(|| Stop::Tool(format!("トレース採取マーカーが不正: {single:?}\n{}", ran.stderr)))?,
    | other => {
      return Err(Stop::Tool(format!(
        "シムが採取モードで1回だけ呼ばれなかった（マーカー: {:?}）:\n{}\n{}",
        other, ran.stdout, ran.stderr
      )));
    },
  };

  let mut traces = Vec::new();
  let entries = fs::read_dir(&out_dir).map_err(|error| Stop::Tool(format!("{}: {error}", out_dir.display())))?;
  for entry in entries {
    let path = entry.map_err(|error| Stop::Tool(error.to_string()))?.path();
    if path.is_file() && path.file_name().and_then(|name| name.to_str()).is_some_and(|name| name.ends_with(".itf.json"))
    {
      traces.push(path);
    }
  }
  traces.sort();
  if traces.len() != expected_count {
    return Err(Stop::Tool(format!(
      "採取済みトレース数 {} がマーカー件数 {expected_count} と一致しない",
      traces.len()
    )));
  }
  Ok((capture_scratch, traces))
}

struct ReplayContext<'a> {
  shim: &'a ShimEnv,
  test_bin: &'a Path,
  test_fn: &'a str,
  work_dir: &'a Path,
  jobs: usize,
}

struct TraceOutcome {
  verdict: MbtVerdict,
  observed: Option<(String, String)>,
  unreadable_reason: Option<String>,
}

fn replay_unmutated_traces(ctx: &ReplayContext<'_>, traces: &[PathBuf]) -> Result<bool, Stop> {
  let failures: Mutex<Vec<String>> = Mutex::new(Vec::new());
  let next_idx = AtomicUsize::new(0);
  let worker_count = ctx.jobs.min(traces.len()).max(1);
  thread::scope(|scope| {
    let mut handles = Vec::with_capacity(worker_count);
    for _ in 0..worker_count {
      handles.push(scope.spawn(|| loop {
        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
        if idx >= traces.len() {
          break;
        }
        let result = replay_one_raw(ctx.shim, ctx.test_bin, ctx.test_fn, ctx.work_dir, &traces[idx]);
        match result {
          | Ok((ran, marker)) => match verify_replay_health(&ran, marker.as_deref()) {
            | ReplayHealth::Passed => {},
            | ReplayHealth::FailedCleanly => {
              let mut guard = failures.lock().unwrap_or_else(|p| p.into_inner());
              guard.push(format!("trace[{idx}] が未変異モデルで失敗した:\n{}\n{}", ran.stdout, ran.stderr));
            },
            | ReplayHealth::Unhealthy(reason) => {
              let mut guard = failures.lock().unwrap_or_else(|p| p.into_inner());
              guard.push(format!("trace[{idx}] が未変異モデルで不健全終了した: {reason}"));
            },
          },
          | Err(Stop::Tool(msg) | Stop::Definition(msg)) => {
            let mut guard = failures.lock().unwrap_or_else(|p| p.into_inner());
            guard.push(format!("trace[{idx}] の実行に失敗: {msg}"));
          },
        }
      }));
    }
    for handle in handles {
      if handle.join().is_err() {
        let mut guard = failures.lock().unwrap_or_else(|p| p.into_inner());
        guard.push("未変異再生ワーカーがパニックした".to_owned());
      }
    }
  });
  let failures = failures.into_inner().unwrap_or_else(|p| p.into_inner());
  if !failures.is_empty() {
    for failure in &failures {
      eprintln!("未変異 MBT 失敗: {failure}");
    }
    return Ok(false);
  }
  Ok(true)
}

fn replay_one_raw(
  shim: &ShimEnv,
  test_bin: &Path,
  test_fn: &str,
  work_dir: &Path,
  trace_file: &Path,
) -> Result<(harness::TimedRan, Option<String>), Stop> {
  let scratch = Scratch::new("fraktory-trace-replay-")?;
  let marker_path = scratch.0.join("marker.txt");
  let ran = run_tool_with_timeout(
    Command::new(test_bin)
      .args(["--exact", test_fn, "--test-threads=1"])
      .current_dir(work_dir)
      .env("PATH", &shim.shim_path)
      .env("QUINT_VERBOSE", "1")
      .env(ENV_MODE, MODE_REPLAY)
      .env(ENV_TRACE_FILE, trace_file)
      .env(ENV_MARKER, &marker_path),
    REPLAY_TIMEOUT,
  )?;
  let marker = fs::read_to_string(&marker_path).ok();
  Ok((ran, marker))
}

struct MutantTraceSummary {
  verdict: TraceOrderVerdict,
  counts: Option<TraceOrderInput>,
  other_divergences: BTreeSet<String>,
  unreadable_reasons: Vec<String>,
}

fn evaluate_mutant_traces(
  ctx: &ReplayContext<'_>,
  definition: &Definition,
  mutant: &Mutant,
  traces: &[PathBuf],
  unmutated_ok: bool,
) -> Result<MutantTraceSummary, Stop> {
  let expectation = definition.expectation(mutant);
  let outcomes: Mutex<Vec<Option<TraceOutcome>>> = Mutex::new((0..traces.len()).map(|_| None).collect());
  let next_idx = AtomicUsize::new(0);
  let worker_count = ctx.jobs.min(traces.len()).max(1);

  thread::scope(|scope| {
    let mut handles = Vec::with_capacity(worker_count);
    for _ in 0..worker_count {
      handles.push(scope.spawn(|| loop {
        let idx = next_idx.fetch_add(1, Ordering::Relaxed);
        if idx >= traces.len() {
          break;
        }
        let outcome = match replay_one_raw(ctx.shim, ctx.test_bin, ctx.test_fn, ctx.work_dir, &traces[idx]) {
          | Ok((ran, marker)) => {
            let (mbt, observed, unreadable_reason) = classify_trace_run(definition, &ran, marker.as_deref());
            let verdict = judge(&[], &[], mbt, expectation).mbt;
            TraceOutcome { verdict, observed, unreadable_reason }
          },
          | Err(Stop::Tool(msg) | Stop::Definition(msg)) => {
            let verdict = judge(&[], &[], Mbt::Unreadable, expectation).mbt;
            TraceOutcome { verdict, observed: None, unreadable_reason: Some(msg) }
          },
        };
        let mut guard = outcomes.lock().unwrap_or_else(|p| p.into_inner());
        guard[idx] = Some(outcome);
      }));
    }
    for handle in handles {
      let _ = handle.join();
    }
  });

  let mut per_trace_verdicts = Vec::with_capacity(traces.len());
  let mut other_divergences = BTreeSet::new();
  let mut unreadable_reasons = Vec::new();
  let outcomes = outcomes.into_inner().unwrap_or_else(|p| p.into_inner());
  for (idx, slot) in outcomes.into_iter().enumerate() {
    match slot {
      | Some(TraceOutcome { verdict, observed, unreadable_reason }) => {
        if matches!(verdict, MbtVerdict::Differs) {
          if let Some((action, item)) = observed {
            other_divergences.insert(format!("{action}/{item}"));
          }
        } else if matches!(verdict, MbtVerdict::Unreadable) {
          unreadable_reasons
            .push(format!("trace[{idx}]: {}", unreadable_reason.unwrap_or_else(|| "判読不能".to_owned())));
        }
        per_trace_verdicts.push(verdict);
      },
      | None => {
        let verdict = judge(&[], &[], Mbt::Unreadable, expectation).mbt;
        per_trace_verdicts.push(verdict);
        unreadable_reasons.push(format!("trace[{idx}]: 結果未回収"));
      },
    }
  }

  let counts = aggregate_counts(unmutated_ok, &per_trace_verdicts);
  let verdict = decide_verdicts(unmutated_ok, &per_trace_verdicts);
  Ok(MutantTraceSummary { verdict, counts, other_divergences, unreadable_reasons })
}

fn check_definition(root: &Path, definition_path: &str, jobs: usize) -> Result<bool, Stop> {
  let definition = load_definition(root, definition_path)?;
  let source = read(&root.join(&definition.spec))?;
  let mut mutated_sources = Vec::with_capacity(definition.mutants.len());
  for mutant in &definition.mutants {
    mutated_sources.push(apply_replacement(&source, &mutant.from, &mutant.to)?);
  }

  let test_bin = build_test_binary(root, &definition.package, &definition.test)?;
  let test_fn = discover_single_test_fn(root, &definition, &test_bin)?;
  let shim = ShimEnv::create()?;

  let copy = copy_qnt_tree(root, &definition.spec)?;
  let work_dir = copy.0.join("crates").join(&definition.package);
  fs::create_dir_all(&work_dir).map_err(|error| Stop::Tool(format!("{}: {error}", work_dir.display())))?;

  let ctx = ReplayContext { shim: &shim, test_bin: &test_bin, test_fn: &test_fn, work_dir: &work_dir, jobs };

  // 1. 未変異モデルの全トレース採取・単独再生（必須）
  let (_unmutated_scratch, unmutated_traces) = capture_traces(&shim, &test_bin, &test_fn, &work_dir, true)?;
  let unmutated_ok = replay_unmutated_traces(&ctx, &unmutated_traces)?;
  if !unmutated_ok {
    return Ok(false);
  }

  // 2. 各変異のトレース採取・単独再生・集計判定
  let mut all_unique = true;
  for (mutant, mutated_source) in definition.mutants.iter().zip(mutated_sources.iter()) {
    write_mutant(&copy.0, &definition.spec, mutated_source)?;
    let typecheck =
      run_tool(Command::new(&shim.real_quint).args(["typecheck", &definition.spec]).current_dir(&copy.0))?;
    if !typecheck.success {
      return Err(Stop::Definition(format!("{}: 変異の写しが型検査に通らない:\n{}", mutant.id, typecheck.output)));
    }
    let (_mutant_scratch, mutant_traces) = capture_traces(&shim, &test_bin, &test_fn, &work_dir, false)?;
    let summary = evaluate_mutant_traces(&ctx, &definition, mutant, &mutant_traces, unmutated_ok)?;
    let (total, passed, matched, differs, unreadable) = match summary.counts {
      | Some(c) => (c.total_traces, c.passed, c.matched, c.differs, c.unreadable),
      | None => (0, 0, 0, 0, 0),
    };
    if summary.verdict.is_unique() {
      println!(
        "  一意 OK: {}（total={total}, passed={passed}, matched={matched}, differs={differs}, unreadable={unreadable}）",
        mutant.id
      );
    } else {
      all_unique = false;
      eprintln!(
        "  一意 FAIL: {}（判定={:?}, 宣言={}/{}, total={total}, passed={passed}, matched={matched}, differs={differs}, unreadable={unreadable}）",
        mutant.id, summary.verdict, mutant.action, mutant.item
      );
      if !summary.other_divergences.is_empty() {
        let others: Vec<&str> = summary.other_divergences.iter().map(String::as_str).collect();
        eprintln!("    宣言外の食い違い: {}", others.join(", "));
      }
      for reason in summary.unreadable_reasons.iter().take(5) {
        eprintln!("    判読不能: {reason}");
      }
    }
  }
  Ok(all_unique)
}

#[cfg(test)]
#[path = "trace_order_test.rs"]
mod tests;
