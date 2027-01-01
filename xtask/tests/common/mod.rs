//! Helpers shared by the tests of `xtask`, including the unit tests under `src`.

use std::{
  io::Write,
  path::Path,
  process::{Command, Stdio},
};

/// Writes `contents` to `path` with mode 0755 from a child process.
///
/// A file that any process holds open for writing cannot be executed on Linux (`ETXTBSY`). If this process opened it,
/// a child that another test thread forks at that moment would inherit the descriptor and keep it until its own `exec`.
pub fn write_executable(path: &Path, contents: impl AsRef<[u8]>) {
  let mut child = Command::new("sh")
    .args(["-c", "cat > \"$1\" && chmod -- 0755 \"$1\"", "sh"])
    .arg(path)
    .stdin(Stdio::piped())
    .spawn()
    .expect("sh starts");
  let written = child.stdin.take().expect("stdin is piped").write_all(contents.as_ref());
  let status = child.wait().expect("sh is waited for");
  assert!(status.success(), "writing {} failed: {status}", path.display());
  written.expect("the contents reach sh");
}
