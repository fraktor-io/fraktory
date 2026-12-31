//! Test binary build, test function discovery, timed execution, and pre-classification harness health checks.

#[cfg(unix)]
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::{
  collections::HashSet,
  env, fs,
  io::{self, Read},
  path::{Path, PathBuf},
  process::{Command, Stdio},
  sync::mpsc,
  thread,
  time::{Duration, Instant},
};

use fraktory_tool_decision::mutate_model::{ItemAt, Mbt, Mismatch, MismatchAt};
use quint_lean::Json;

use super::super::{index_of, run_tool, strip_nondet_picks, Definition, Stop, PARSE_ITEM};

const MAX_REPLAY_OUTPUT: usize = 16 * 1024 * 1024;
const PIPE_DRAIN_TIMEOUT: Duration = Duration::from_millis(500);
const POST_KILL_DRAIN_TIMEOUT: Duration = Duration::from_secs(2);

/// Output and termination state of a bounded-timeout subprocess execution, with stdout and stderr kept separate.
pub(super) struct TimedRan {
  pub(super) code: Option<i32>,
  pub(super) signal: Option<i32>,
  pub(super) timed_out: bool,
  pub(super) stdout: String,
  pub(super) stderr: String,
  pub(super) output_truncated: bool,
  pub(super) io_error: Option<String>,
}

/// Outcome of verifying execution health before running [`MismatchAt::read`].
#[derive(Debug, PartialEq, Eq)]
pub(super) enum ReplayHealth {
  Passed,
  FailedCleanly,
  Unhealthy(String),
}

#[derive(Debug, PartialEq, Eq)]
enum HarnessOutcome {
  Ok,
  Failed,
}

/// Builds the MBT test binary once with `QUINT_VERBOSE=1` and returns its executable path.
pub(super) fn build_test_binary(root: &Path, package: &str, test: &str) -> Result<PathBuf, Stop> {
  let ran = run_tool(
    Command::new("cargo")
      .args(["test", "-p", package, "--test", test, "--no-run", "--locked", "--message-format=json"])
      .current_dir(root)
      .env("QUINT_VERBOSE", "1"),
  )?;
  if !ran.success {
    return Err(Stop::Tool(format!("テストバイナリのビルドに失敗した（{package} / {test}）:\n{}", ran.output)));
  }
  let mut executable: Option<PathBuf> = None;
  for line in ran.output.lines() {
    let trimmed = line.trim();
    if !trimmed.starts_with('{') {
      continue;
    }
    let Ok(json) = Json::read("cargo-message", trimmed) else {
      continue;
    };
    if json.get("reason").and_then(Json::as_str) != Some("compiler-artifact") {
      continue;
    }
    let target_name = json.get("target").and_then(|t| t.get("name")).and_then(Json::as_str);
    if target_name != Some(test) {
      continue;
    }
    if let Some(path) = json.get("executable").and_then(Json::as_str) {
      executable = Some(PathBuf::from(path));
    }
  }
  executable.ok_or_else(|| Stop::Tool(format!("ビルド出力から {package}/{test} のテスト実行ファイルを見つけられない")))
}

/// Discovers the single non-ignored `#[quint_run]` test function in the MBT test binary.
pub(super) fn discover_single_test_fn(root: &Path, definition: &Definition, test_bin: &Path) -> Result<String, Stop> {
  let all = list_tests(test_bin, false)?;
  let ignored: HashSet<String> = list_tests(test_bin, true)?.into_iter().collect();
  let active: Vec<String> = all.into_iter().filter(|name| !ignored.contains(name)).collect();
  if let [single] = active.as_slice() {
    return Ok(single.clone());
  }
  if active.is_empty() {
    return Err(Stop::Tool(format!("{}: 有効なテスト関数が 0 件である", test_bin.display())));
  }
  let driver_path = root.join(format!("crates/{}/tests/{}.rs", definition.package, definition.test));
  let source =
    fs::read_to_string(&driver_path).map_err(|error| Stop::Tool(format!("{}: {error}", driver_path.display())))?;
  let quint_run_fns = extract_quint_run_fn_names(&source);
  let matched: Vec<String> = active.into_iter().filter(|name| quint_run_fns.contains(name)).collect();
  match matched.as_slice() {
    | [single] => Ok(single.clone()),
    | [] => Err(Stop::Tool(format!("{}: 有効な #[quint_run] テスト関数が 0 件である", driver_path.display()))),
    | many => Err(Stop::Tool(format!(
      "{}: 有効な #[quint_run] テスト関数が複数あり一意に絞れない: {}",
      driver_path.display(),
      many.join(", ")
    ))),
  }
}

fn extract_quint_run_fn_names(source: &str) -> HashSet<String> {
  let mut names = HashSet::new();
  let mut saw_quint_run = false;
  for line in source.lines() {
    let trimmed = line.trim();
    if trimmed.starts_with("#[quint_run") {
      saw_quint_run = true;
      continue;
    }
    if !saw_quint_run {
      continue;
    }
    if trimmed.is_empty() || trimmed.starts_with("#[") || trimmed.starts_with("//") {
      continue;
    }
    if let Some(rest) = trimmed.strip_prefix("fn ") {
      let ident: String = rest.chars().take_while(|c| c.is_ascii_alphanumeric() || *c == '_').collect();
      if !ident.is_empty() {
        names.insert(ident);
      }
    }
    saw_quint_run = false;
  }
  names
}

fn list_tests(test_bin: &Path, ignored_only: bool) -> Result<Vec<String>, Stop> {
  let mut cmd = Command::new(test_bin);
  cmd.args(["--list", "--format=terse"]);
  if ignored_only {
    cmd.arg("--ignored");
  }
  let ran = run_tool(&mut cmd)?;
  if !ran.success {
    return Err(Stop::Tool(format!("{}: テスト一覧の取得に失敗した:\n{}", test_bin.display(), ran.output)));
  }
  let mut names = Vec::new();
  for line in ran.output.lines() {
    if let Some(name) = line.strip_suffix(": test") {
      let trimmed = name.trim();
      if !trimmed.is_empty() {
        names.push(trimmed.to_owned());
      }
    }
  }
  Ok(names)
}

/// Resolves the absolute path of the real `quint` executable from the current `PATH`.
pub(super) fn resolve_real_quint() -> Result<PathBuf, Stop> {
  let path_var = env::var_os("PATH").ok_or_else(|| Stop::Tool("PATH が設定されていない".to_owned()))?;
  let cwd = env::current_dir().map_err(|error| Stop::Tool(format!("カレントディレクトリを取得できない: {error}")))?;
  resolve_quint_in_path(&path_var, &cwd)
}

pub(super) fn resolve_quint_in_path(path_var: &std::ffi::OsStr, cwd: &Path) -> Result<PathBuf, Stop> {
  for dir in env::split_paths(path_var) {
    let resolved_dir = if dir.is_relative() { cwd.join(&dir) } else { dir };
    let candidate = resolved_dir.join("quint");
    if is_executable_file(&candidate) {
      return Ok(candidate);
    }
  }
  Err(Stop::Tool("PATH 上に quint 実行ファイルが見つからない".to_owned()))
}

#[cfg(unix)]
fn is_executable_file(path: &Path) -> bool {
  use std::os::unix::fs::PermissionsExt;
  fs::metadata(path).is_ok_and(|meta| meta.is_file() && (meta.permissions().mode() & 0o111 != 0))
}

#[cfg(not(unix))]
fn is_executable_file(path: &Path) -> bool {
  path.is_file()
}

/// Parses a single Rust test harness summary line strictly from stdout, rejecting missing, duplicate, or inconsistent
/// counts.
fn parse_stdout_harness_summary(stdout: &str) -> Result<HarnessOutcome, String> {
  let summary_lines: Vec<&str> =
    stdout.lines().map(str::trim).filter(|line| line.starts_with("test result:")).collect();
  let [line] = summary_lines.as_slice() else {
    return Err(format!("stdout のテスト結果サマリ行がちょうど 1 行でない（検出 {} 行）", summary_lines.len()));
  };
  let rest = line.strip_prefix("test result: ").ok_or_else(|| format!("test result 接頭辞の形式が不正: {line:?}"))?;
  let (outcome, fields_str) = if let Some(after) = rest.strip_prefix("ok. ") {
    (HarnessOutcome::Ok, after)
  } else if let Some(after) = rest.strip_prefix("FAILED. ") {
    (HarnessOutcome::Failed, after)
  } else {
    return Err(format!("テスト結果サマリの状態が不正: {line:?}"));
  };
  let parts: Vec<&str> = fields_str.split(';').map(str::trim).collect();
  let (core, trailing) = match parts.as_slice() {
    | [p0, p1, p2, p3, p4] => ([*p0, *p1, *p2, *p3, *p4], None),
    | [p0, p1, p2, p3, p4, tail] => ([*p0, *p1, *p2, *p3, *p4], Some(*tail)),
    | _ => return Err(format!("テスト結果サマリの項目数が不正（5〜6項目のみ許可）: {line:?}")),
  };
  let passed = parse_count_field(core[0], "passed")?;
  let failed = parse_count_field(core[1], "failed")?;
  let ignored = parse_count_field(core[2], "ignored")?;
  let measured = parse_count_field(core[3], "measured")?;
  let _filtered = parse_count_field(core[4], "filtered out")?;
  if let Some(tail) = trailing {
    if !tail.is_empty() && !is_valid_finished_in(tail) {
      return Err(format!("テスト結果サマリの末尾項目が不正: {line:?}"));
    }
  }
  if ignored != 0 || measured != 0 {
    return Err(format!("ignored ({ignored}) または measured ({measured}) が 0 でない: {line:?}"));
  }
  match outcome {
    | HarnessOutcome::Ok if passed == 1 && failed == 0 => Ok(HarnessOutcome::Ok),
    | HarnessOutcome::Failed if passed == 0 && failed == 1 => Ok(HarnessOutcome::Failed),
    | _ => Err(format!("テスト結果サマリの件数が単一テスト実行と矛盾: {line:?}")),
  }
}

fn is_valid_finished_in(part: &str) -> bool {
  let Some(rest) = part.strip_prefix("finished in ") else {
    return false;
  };
  let Some(num) = rest.strip_suffix('s') else {
    return false;
  };
  if num.is_empty() {
    return false;
  }
  let mut segments = num.split('.');
  match (segments.next(), segments.next(), segments.next()) {
    | (Some(whole), None, None) => !whole.is_empty() && whole.bytes().all(|b| b.is_ascii_digit()),
    | (Some(whole), Some(frac), None) => {
      !whole.is_empty()
        && !frac.is_empty()
        && whole.bytes().all(|b| b.is_ascii_digit())
        && frac.bytes().all(|b| b.is_ascii_digit())
    },
    | _ => false,
  }
}

fn parse_count_field(part: &str, suffix: &str) -> Result<u64, String> {
  let num = part
    .strip_suffix(suffix)
    .and_then(|s| s.strip_suffix(' '))
    .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
    .ok_or_else(|| format!("サマリ項目 `{suffix}` の形式が不正: {part:?}"))?;
  num.parse::<u64>().map_err(|_| format!("サマリ項目 `{suffix}` の数値が不正: {part:?}"))
}

/// Verifies process termination, output integrity, and strict stdout harness summary before any classification.
pub(super) fn verify_process_and_summary(ran: &TimedRan) -> ReplayHealth {
  if ran.timed_out {
    return ReplayHealth::Unhealthy("実行がタイムアウトした".to_owned());
  }
  if let Some(signal) = ran.signal {
    return ReplayHealth::Unhealthy(format!("シグナル {signal} で異常終了した"));
  }
  if ran.output_truncated {
    return ReplayHealth::Unhealthy("出力が上限を超過して切り詰められた".to_owned());
  }
  if let Some(ref error) = ran.io_error {
    return ReplayHealth::Unhealthy(format!("出力パイプの読み取りに失敗した: {error}"));
  }
  let summary = match parse_stdout_harness_summary(&ran.stdout) {
    | Ok(summary) => summary,
    | Err(reason) => return ReplayHealth::Unhealthy(reason),
  };
  match (ran.code, summary) {
    | (Some(0), HarnessOutcome::Ok) => ReplayHealth::Passed,
    | (Some(101), HarnessOutcome::Failed) => ReplayHealth::FailedCleanly,
    | (Some(code), outcome) => {
      ReplayHealth::Unhealthy(format!("終了コード {code} が stdout サマリ（{outcome:?}）と矛盾する"))
    },
    | (None, _) => ReplayHealth::Unhealthy("終了コードを取得できない異常終了".to_owned()),
  }
}

/// Verifies shim marker, normal exit status, output integrity, and stdout harness summary before `MismatchAt::read`.
pub(super) fn verify_replay_health(ran: &TimedRan, marker_content: Option<&str>) -> ReplayHealth {
  let health = verify_process_and_summary(ran);
  if matches!(health, ReplayHealth::Unhealthy(_)) {
    return health;
  }
  let marker_lines: Vec<&str> = marker_content.unwrap_or("").lines().map(str::trim).filter(|l| !l.is_empty()).collect();
  if marker_lines.as_slice() != ["replay:1"] {
    return ReplayHealth::Unhealthy(format!("シムマーカー検証失敗（期待 [\"replay:1\"]、実際 {:?}）", marker_lines));
  }
  health
}

/// Classifies one single-trace replay into [`Mbt`], enforcing health checks before reading divergence output.
pub(super) fn classify_trace_run(
  definition: &Definition,
  ran: &TimedRan,
  marker_content: Option<&str>,
) -> (Mbt, Option<(String, String)>, Option<String>) {
  match verify_replay_health(ran, marker_content) {
    | ReplayHealth::Passed => (Mbt::Passed, None, None),
    | ReplayHealth::Unhealthy(reason) => (Mbt::Unreadable, None, Some(reason)),
    | ReplayHealth::FailedCleanly => {
      let combined = format!("{}\n{}", ran.stdout, ran.stderr);
      let sanitized = strip_nondet_picks(&combined);
      match MismatchAt::read(sanitized.as_bytes()) {
        | Some(mismatch) => {
          let text = |range: std::ops::Range<usize>| sanitized.get(range).unwrap_or_default().to_owned();
          let action_name = text(mismatch.action.range());
          let item_name = match mismatch.item {
            | ItemAt::Parse => PARSE_ITEM.to_owned(),
            | ItemAt::Field(span) => text(span.range()),
          };
          let mbt = Mbt::Diverged(Mismatch {
            action: index_of(&definition.actions, &action_name),
            item: index_of(&definition.items, &item_name),
          });
          (mbt, Some((action_name, item_name)), None)
        },
        | None => (Mbt::Unreadable, None, Some("失敗出力から食い違った action と項目を読み取れない".to_owned())),
      }
    },
  }
}

enum PipeReadResult {
  Ok(Vec<u8>),
  Truncated,
  IoError(String),
}

fn read_bounded<R: Read>(mut reader: R, limit: usize) -> PipeReadResult {
  let mut buffer = Vec::new();
  let mut chunk = [0u8; 8192];
  loop {
    match reader.read(&mut chunk) {
      | Ok(0) => return PipeReadResult::Ok(buffer),
      | Ok(count) => {
        if buffer.len().saturating_add(count) > limit {
          return PipeReadResult::Truncated;
        }
        buffer.extend_from_slice(&chunk[..count]);
      },
      | Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
      | Err(error) => return PipeReadResult::IoError(error.to_string()),
    }
  }
}

fn kill_process_group(pgid: u32) {
  #[cfg(unix)]
  {
    // Ubuntu 24.04 の procps 4.0.4 では `--` なしの負の PID が 1 桁しか読まれず、また `-s KILL -- -37` は
    // 小さい pgid を信号番号と誤認し得るため、`-9` を先頭に置いて `--` で区切って `-<pgid>` を渡す。
    let _ =
      Command::new("kill").args(["-9", "--", &format!("-{pgid}")]).stdout(Stdio::null()).stderr(Stdio::null()).status();
  }
  #[cfg(not(unix))]
  let _ = pgid;
}

fn terminate_process_tree(child: &mut std::process::Child, pgid: u32) {
  kill_process_group(pgid);
  let _ = child.kill();
}

struct PipeDrainState {
  out_bytes: Vec<u8>,
  err_bytes: Vec<u8>,
  out_received: bool,
  err_received: bool,
  output_truncated: bool,
  io_error: Option<String>,
}

impl PipeDrainState {
  fn drain_until(&mut self, rx: &mpsc::Receiver<(bool, PipeReadResult)>, deadline: Instant) -> bool {
    while !(self.out_received && self.err_received) {
      let remaining = deadline.saturating_duration_since(Instant::now());
      match rx.recv_timeout(remaining) {
        | Ok((is_stdout, PipeReadResult::Ok(bytes))) => {
          if is_stdout {
            self.out_bytes = bytes;
            self.out_received = true;
          } else {
            self.err_bytes = bytes;
            self.err_received = true;
          }
        },
        | Ok((is_stdout, PipeReadResult::Truncated)) => {
          self.output_truncated = true;
          if is_stdout {
            self.out_received = true;
          } else {
            self.err_received = true;
          }
        },
        | Ok((is_stdout, PipeReadResult::IoError(msg))) => {
          if self.io_error.is_none() {
            self.io_error = Some(msg);
          }
          if is_stdout {
            self.out_received = true;
          } else {
            self.err_received = true;
          }
        },
        | Err(_) => return false,
      }
    }
    true
  }
}

/// Runs a subprocess in its own process group with a wall-clock timeout and bounded, non-blocking pipe collection.
pub(super) fn run_tool_with_timeout(command: &mut Command, timeout: Duration) -> Result<TimedRan, Stop> {
  let program = command.get_program().to_string_lossy().into_owned();
  #[cfg(unix)]
  command.process_group(0);
  let mut child = command
    .stdout(Stdio::piped())
    .stderr(Stdio::piped())
    .spawn()
    .map_err(|error| Stop::Tool(format!("{program}: {error}")))?;
  let pgid = child.id();
  let Some(stdout) = child.stdout.take() else {
    terminate_process_tree(&mut child, pgid);
    let _ = child.wait();
    return Err(Stop::Tool(format!("{program}: stdout のパイプを開けなかった")));
  };
  let Some(stderr) = child.stderr.take() else {
    terminate_process_tree(&mut child, pgid);
    let _ = child.wait();
    return Err(Stop::Tool(format!("{program}: stderr のパイプを開けなかった")));
  };
  let (tx, rx) = mpsc::channel();
  let tx_out = tx.clone();
  let out_handle = thread::spawn(move || {
    let _ = tx_out.send((true, read_bounded(stdout, MAX_REPLAY_OUTPUT)));
  });
  let err_handle = thread::spawn(move || {
    let _ = tx.send((false, read_bounded(stderr, MAX_REPLAY_OUTPUT)));
  });

  let deadline = Instant::now() + timeout;
  let mut timed_out = false;
  let status = loop {
    match child.try_wait().map_err(|error| Stop::Tool(format!("{program}: {error}")))? {
      | Some(status) => break status,
      | None => {
        if Instant::now() >= deadline {
          timed_out = true;
          terminate_process_tree(&mut child, pgid);
          break child.wait().map_err(|error| Stop::Tool(format!("{program}: {error}")))?;
        }
        thread::sleep(Duration::from_millis(10));
      },
    }
  };

  let mut drain = PipeDrainState {
    out_bytes: Vec::new(),
    err_bytes: Vec::new(),
    out_received: false,
    err_received: false,
    output_truncated: false,
    io_error: None,
  };
  if !drain.drain_until(&rx, Instant::now() + PIPE_DRAIN_TIMEOUT) {
    kill_process_group(pgid);
    if drain.io_error.is_none() {
      drain.io_error = Some("子孫プロセスがパイプを保持したためプロセスグループを終了した".to_owned());
    }
    let _ = drain.drain_until(&rx, Instant::now() + POST_KILL_DRAIN_TIMEOUT);
  }
  if drain.out_received {
    let _ = out_handle.join();
  }
  if drain.err_received {
    let _ = err_handle.join();
  }

  #[cfg(unix)]
  let signal = status.signal();
  #[cfg(not(unix))]
  let signal = None;

  Ok(TimedRan {
    code: status.code(),
    signal,
    timed_out,
    stdout: String::from_utf8_lossy(&drain.out_bytes).into_owned(),
    stderr: String::from_utf8_lossy(&drain.err_bytes).into_owned(),
    output_truncated: drain.output_truncated,
    io_error: drain.io_error,
  })
}
