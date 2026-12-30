//! `cargo xtask check-local-paths`: rejects home directories of real users in every tracked text file.
//!
//! The decision is `fraktory_tool_decision::home_path`. The logs of CI are public, so the output holds only the file
//! and the line number, never the path that was found.

use std::{
  fs,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
};

use fraktory_tool_decision::home_path::exposes_home;

use crate::quint_lean;

const USAGE: &str = "使い方: cargo xtask check-local-paths";

/// Runs `cargo xtask check-local-paths`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  if !args.is_empty() {
    eprintln!("{USAGE}");
    return ExitCode::from(2);
  }
  match quint_lean::repository_root() {
    | Ok(root) => check(&root),
    | Err(error) => {
      eprintln!("{error}");
      ExitCode::from(2)
    },
  }
}

/// Checks the tracked files of the repository at `root`.
pub(crate) fn check(root: &Path) -> ExitCode {
  let findings = match tracked_files(root).and_then(|files| findings(root, &files)) {
    | Ok(findings) => findings,
    | Err(error) => {
      eprintln!("check-local-paths: {error}");
      return ExitCode::from(2);
    },
  };
  if findings.is_empty() {
    println!("check-local-paths: 手元のホームのパスはありません。");
    return ExitCode::SUCCESS;
  }
  for finding in &findings {
    println!("{finding}");
  }
  println!(
    "check-local-paths: {} 行に手元のホームのパスがあります。直し方は docs/tooling.md の「手元のホームのパスの検査」にあります。",
    findings.len()
  );
  ExitCode::FAILURE
}

/// Every tracked path, relative to `root`, without the submodules.
fn tracked_files(root: &Path) -> Result<Vec<PathBuf>, String> {
  let output = Command::new("git")
    .args(["ls-files", "-z"])
    .current_dir(root)
    .output()
    .map_err(|error| format!("git ls-files を起動できません: {error}"))?;
  if !output.status.success() {
    return Err("git ls-files が失敗しました".to_owned());
  }
  Ok(output.stdout.split(|&byte| byte == 0).filter(|path| !path.is_empty()).map(to_path).collect())
}

#[cfg(unix)]
fn to_path(raw: &[u8]) -> PathBuf {
  use std::os::unix::ffi::OsStrExt;
  PathBuf::from(std::ffi::OsStr::from_bytes(raw))
}

#[cfg(not(unix))]
fn to_path(raw: &[u8]) -> PathBuf {
  PathBuf::from(String::from_utf8_lossy(raw).into_owned())
}

/// `<file>:<line>` of every line that the decision rejects. A file with a NUL byte is binary and is skipped.
fn findings(root: &Path, files: &[PathBuf]) -> Result<Vec<String>, String> {
  let mut found = Vec::new();
  for file in files {
    let name = printable(file);
    let Some(content) = content(&root.join(file)).map_err(|error| format!("{name} を読めません: {}", error.kind()))?
    else {
      continue;
    };
    if content.contains(&0) {
      continue;
    }
    for (index, line) in content.split(|&byte| byte == b'\n').enumerate() {
      if exposes_home(line) {
        found.push(format!("{name}:{}", index + 1));
      }
    }
  }
  Ok(found)
}

/// What git records for the path: the target of a symbolic link, or the bytes of a file. `None` for a submodule.
fn content(path: &Path) -> std::io::Result<Option<Vec<u8>>> {
  let kind = fs::symlink_metadata(path)?.file_type();
  if kind.is_symlink() {
    return Ok(Some(fs::read_link(path)?.into_os_string().into_encoded_bytes()));
  }
  if kind.is_dir() {
    return Ok(None);
  }
  fs::read(path).map(Some)
}

/// The path without control characters, which a workflow command or a terminal could interpret.
fn printable(path: &Path) -> String {
  path.to_string_lossy().chars().map(|c| if c.is_control() { ' ' } else { c }).collect()
}
