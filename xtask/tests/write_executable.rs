//! Tests of `write_executable`, the helper that the other tests write their stubs with.
#![cfg(unix)]

mod common;

use std::{
  env, fs,
  os::unix::fs::PermissionsExt,
  path::{Path, PathBuf},
  process::{self, Command},
};

use common::write_executable;

/// Set in the process that writes the file, which is this test run again in the temporary directory.
const WRITER: &str = "XTASK_WRITE_EXECUTABLE_WRITER";
const SCRIPT: &str = "#!/bin/sh\necho ran\n";

struct TempDir(PathBuf);

impl Drop for TempDir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

/// The name is relative to the current directory, which all threads share, so another process writes the file.
#[test]
fn a_relative_name_that_starts_with_a_hyphen_is_not_an_option() {
  if env::var_os(WRITER).is_some() {
    write_executable(Path::new("-stub"), SCRIPT);
    return;
  }
  let dir = TempDir(env::temp_dir().join(format!("xtask-write-executable-{}", process::id())));
  let _ = fs::remove_dir_all(&dir.0);
  fs::create_dir_all(&dir.0).expect("create temp dir");

  let writer = Command::new(env::current_exe().expect("path of this test"))
    .args(["--exact", "a_relative_name_that_starts_with_a_hyphen_is_not_an_option"])
    .current_dir(&dir.0)
    .env(WRITER, "1")
    .output()
    .expect("the writer starts");
  assert!(writer.status.success(), "{}", String::from_utf8_lossy(&writer.stdout));

  let stub = dir.0.join("-stub");
  assert_eq!(fs::read_to_string(&stub).expect("the file is written"), SCRIPT);
  assert_eq!(fs::metadata(&stub).expect("metadata").permissions().mode() & 0o777, 0o755);
  let run = Command::new(&stub).output().expect("the file runs");
  assert_eq!((run.status.code(), run.stdout.as_slice()), (Some(0), b"ran\n".as_slice()));
}
