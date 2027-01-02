//! Rust-implemented `quint` shim for `cargo xtask check-mutant-trace-order`.
//!
//! Invoked via a minimal 2-line `exec` trampoline named `quint` placed at the front of `PATH`.
//! Supports two modes controlled by `FRAKTORY_QUINT_SHIM_MODE`:
//! - `capture`: validates `--out-itf` and `--n-traces`, delegates to the real `quint` binary, verifies that
//!   exactly `n-traces` (> 0) `.itf.json` files were produced, copies them to `FRAKTORY_QUINT_SHIM_OUT_DIR`
//!   in sorted order, and appends `capture:<n>` to `FRAKTORY_QUINT_SHIM_MARKER`.
//! - `replay`: validates `--out-itf` and `--n-traces`, copies the single trace `FRAKTORY_QUINT_SHIM_TRACE_FILE`
//!   to the target path derived from `--out-itf`, and appends `replay:1` to `FRAKTORY_QUINT_SHIM_MARKER`.

use std::{
  env,
  fs::{self, OpenOptions},
  io::Write,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
};

pub(super) const ENV_MODE: &str = "FRAKTORY_QUINT_SHIM_MODE";
pub(super) const ENV_REAL_QUINT: &str = "FRAKTORY_QUINT_SHIM_REAL_QUINT";
pub(super) const ENV_OUT_DIR: &str = "FRAKTORY_QUINT_SHIM_OUT_DIR";
pub(super) const ENV_TRACE_FILE: &str = "FRAKTORY_QUINT_SHIM_TRACE_FILE";
pub(super) const ENV_MARKER: &str = "FRAKTORY_QUINT_SHIM_MARKER";

pub(super) const MODE_CAPTURE: &str = "capture";
pub(super) const MODE_REPLAY: &str = "replay";

/// Runs the internal `_quint-trace-shim` subcommand.
pub(crate) fn run_quint_trace_shim(args: &[String]) -> ExitCode {
  let mode = match env::var(ENV_MODE) {
    | Ok(mode) if !mode.is_empty() => mode,
    | _ => {
      eprintln!("quint-trace-shim: {ENV_MODE} が設定されていない");
      return ExitCode::from(2);
    },
  };
  let marker = match env::var(ENV_MARKER) {
    | Ok(path) if !path.is_empty() => PathBuf::from(path),
    | _ => {
      eprintln!("quint-trace-shim: {ENV_MARKER} が設定されていない");
      return ExitCode::from(2);
    },
  };
  let (out_itf, n_traces) = match parse_quint_run_args(args) {
    | Ok(parsed) => parsed,
    | Err(message) => {
      eprintln!("quint-trace-shim: {message}");
      return ExitCode::from(2);
    },
  };

  match mode.as_str() {
    | MODE_CAPTURE => run_capture(args, &out_itf, n_traces, &marker),
    | MODE_REPLAY => run_replay(&out_itf, &marker),
    | other => {
      eprintln!("quint-trace-shim: 不正なモード: {other}");
      ExitCode::from(2)
    },
  }
}

/// Extracts `--out-itf` and `--n-traces` from `quint run` arguments, failing closed if either is missing or invalid.
pub(super) fn parse_quint_run_args(args: &[String]) -> Result<(String, usize), String> {
  let mut out_itf: Option<String> = None;
  let mut n_traces_raw: Option<String> = None;
  let mut index = 0;
  while index < args.len() {
    let arg = &args[index];
    if arg == "--out-itf" {
      let Some(val) = args.get(index + 1) else {
        return Err("--out-itf の値がない".to_owned());
      };
      out_itf = Some(val.clone());
      index += 2;
    } else if let Some(val) = arg.strip_prefix("--out-itf=") {
      out_itf = Some(val.to_owned());
      index += 1;
    } else if arg == "--n-traces" {
      let Some(val) = args.get(index + 1) else {
        return Err("--n-traces の値がない".to_owned());
      };
      n_traces_raw = Some(val.clone());
      index += 2;
    } else if let Some(val) = arg.strip_prefix("--n-traces=") {
      n_traces_raw = Some(val.to_owned());
      index += 1;
    } else {
      index += 1;
    }
  }
  let out_itf = out_itf.filter(|value| !value.is_empty()).ok_or_else(|| "--out-itf 引数がない".to_owned())?;
  let n_traces_raw =
    n_traces_raw.filter(|value| !value.is_empty()).ok_or_else(|| "--n-traces 引数がない".to_owned())?;
  let n_traces: usize =
    n_traces_raw.parse().map_err(|_| format!("--n-traces の値が正の整数でない: {n_traces_raw:?}"))?;
  if n_traces == 0 {
    return Err("--n-traces が 0 である".to_owned());
  }
  Ok((out_itf, n_traces))
}

fn append_marker(marker: &Path, line: &str) -> Result<(), String> {
  let mut file = OpenOptions::new()
    .create(true)
    .append(true)
    .open(marker)
    .map_err(|error| format!("{}: {error}", marker.display()))?;
  writeln!(file, "{line}").map_err(|error| format!("{}: {error}", marker.display()))
}

fn collect_itf_files(dir: &Path) -> Result<Vec<PathBuf>, String> {
  let entries = fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
  let mut files = Vec::new();
  for entry in entries {
    let path = entry.map_err(|error| error.to_string())?.path();
    if path.is_file() && path.file_name().and_then(|name| name.to_str()).is_some_and(|name| name.ends_with(".itf.json"))
    {
      files.push(path);
    }
  }
  files.sort();
  Ok(files)
}

fn run_capture(args: &[String], out_itf: &str, n_traces: usize, marker: &Path) -> ExitCode {
  let real_quint = match env::var(ENV_REAL_QUINT) {
    | Ok(path) if !path.is_empty() => path,
    | _ => {
      eprintln!("quint-trace-shim: {ENV_REAL_QUINT} が設定されていない");
      return ExitCode::from(2);
    },
  };
  let out_dir = match env::var(ENV_OUT_DIR) {
    | Ok(path) if !path.is_empty() => PathBuf::from(path),
    | _ => {
      eprintln!("quint-trace-shim: {ENV_OUT_DIR} が設定されていない");
      return ExitCode::from(2);
    },
  };

  let status = match Command::new(&real_quint).args(args).status() {
    | Ok(status) => status,
    | Err(error) => {
      eprintln!("quint-trace-shim: {real_quint}: {error}");
      return ExitCode::FAILURE;
    },
  };
  if !status.success() {
    let code = status.code().unwrap_or(1);
    let clamped = u8::try_from(code).unwrap_or(1);
    return ExitCode::from(if clamped == 0 { 1 } else { clamped });
  }

  let itf_path = Path::new(out_itf);
  let itf_dir = itf_path.parent().filter(|parent| !parent.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
  let files = match collect_itf_files(itf_dir) {
    | Ok(files) => files,
    | Err(error) => {
      eprintln!("quint-trace-shim: 採取ディレクトリを読めない: {error}");
      return ExitCode::FAILURE;
    },
  };
  if files.len() != n_traces {
    eprintln!("quint-trace-shim: 採取トレース数 {} が --n-traces {} と一致しない", files.len(), n_traces);
    return ExitCode::FAILURE;
  }
  if let Err(error) = fs::create_dir_all(&out_dir) {
    eprintln!("quint-trace-shim: {}: {error}", out_dir.display());
    return ExitCode::FAILURE;
  }
  for (index, src) in files.iter().enumerate() {
    let dest = out_dir.join(format!("trace_{index:04}.itf.json"));
    if let Err(error) = fs::copy(src, &dest) {
      eprintln!("quint-trace-shim: {} -> {}: {error}", src.display(), dest.display());
      return ExitCode::FAILURE;
    }
  }
  if let Err(error) = append_marker(marker, &format!("capture:{n_traces}")) {
    eprintln!("quint-trace-shim: {error}");
    return ExitCode::FAILURE;
  }
  ExitCode::SUCCESS
}

fn run_replay(out_itf: &str, marker: &Path) -> ExitCode {
  let trace_file = match env::var(ENV_TRACE_FILE) {
    | Ok(path) if !path.is_empty() => PathBuf::from(path),
    | _ => {
      eprintln!("quint-trace-shim: {ENV_TRACE_FILE} が設定されていない");
      return ExitCode::from(2);
    },
  };
  let target = PathBuf::from(out_itf.replace("{seq}", "0"));
  if let Some(parent) = target.parent().filter(|parent| !parent.as_os_str().is_empty()) {
    if let Err(error) = fs::create_dir_all(parent) {
      eprintln!("quint-trace-shim: {}: {error}", parent.display());
      return ExitCode::FAILURE;
    }
  }
  if let Err(error) = fs::copy(&trace_file, &target) {
    eprintln!("quint-trace-shim: {} -> {}: {error}", trace_file.display(), target.display());
    return ExitCode::FAILURE;
  }
  if let Err(error) = append_marker(marker, "replay:1") {
    eprintln!("quint-trace-shim: {error}");
    return ExitCode::FAILURE;
  }
  ExitCode::SUCCESS
}
