//! Integration tests of `xtask import-domain`, which adds the `FraktoryDomain` import to the generated
//! `FraktoryDot.lean`.

use std::{
  env, fs,
  path::PathBuf,
  process::Command,
  sync::atomic::{AtomicUsize, Ordering},
};

const IMPORT: &str = "public import FraktoryVerification.Generated.FraktoryDomain\n";

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct Sandbox {
  dir: PathBuf,
}

impl Drop for Sandbox {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.dir);
  }
}

/// Runs the command on a file with `source` and returns the exit code, the standard error, and the file afterwards.
/// The file must be the only one left in its directory, since `check-generated` rejects stray files.
fn import_domain(source: &[u8]) -> (Option<i32>, String, Vec<u8>) {
  let id = COUNTER.fetch_add(1, Ordering::Relaxed);
  let dir = env::temp_dir().join(format!("xtask-import-domain-{}-{id}", std::process::id()));
  fs::create_dir_all(&dir).expect("create sandbox");
  let sandbox = Sandbox { dir };
  let file = sandbox.dir.join("FraktoryDot.lean");
  fs::write(&file, source).expect("write the source");
  let output =
    Command::new(env!("CARGO_BIN_EXE_xtask")).arg("import-domain").arg(&file).output().expect("run import-domain");
  let left: Vec<_> =
    fs::read_dir(&sandbox.dir).expect("list the sandbox").map(|entry| entry.expect("entry").file_name()).collect();
  assert_eq!(left, ["FraktoryDot.lean"]);
  let after = fs::read(&file).expect("read the result");
  (output.status.code(), String::from_utf8_lossy(&output.stderr).into_owned(), after)
}

fn assert_imported(source: &[u8], expected: &[u8]) {
  let (code, report, after) = import_domain(source);
  assert_eq!(code, Some(0), "{report}");
  assert_eq!(String::from_utf8_lossy(&after), String::from_utf8_lossy(expected));
  assert_eq!(after, expected);
}

fn assert_rejected(source: &[u8], count: usize) {
  let (code, report, after) = import_domain(source);
  assert_eq!(code, Some(1), "{report}");
  assert!(report.contains(&format!("{count} か所")), "{report}");
  assert_eq!(after, source);
}

#[test]
fn the_import_follows_the_only_aeneas_import() {
  assert_imported(
    b"module\npublic import Aeneas\nopen Aeneas\n",
    b"module\npublic import Aeneas\npublic import FraktoryVerification.Generated.FraktoryDomain\nopen Aeneas\n",
  );
}

#[test]
fn the_committed_file_is_reproduced_byte_for_byte() {
  let committed = fs::read_to_string("../verification/lean/FraktoryVerification/Generated/FraktoryDot.lean")
    .expect("read the committed file");
  assert_eq!(committed.matches(IMPORT).count(), 1);
  assert_imported(committed.replacen(IMPORT, "", 1).as_bytes(), committed.as_bytes());
}

#[test]
fn every_other_byte_is_kept() {
  assert_imported(
    b"-- \xff\r\npublic import Aeneas\n\r\n\nend",
    b"-- \xff\r\npublic import Aeneas\npublic import FraktoryVerification.Generated.FraktoryDomain\n\r\n\nend",
  );
}

#[test]
fn an_aeneas_import_without_a_newline_on_both_sides_is_rejected_and_kept() {
  assert_rejected(b"public import Aeneas\nopen Aeneas\n", 0);
  assert_rejected(b"module\npublic import Aeneas", 0);
  assert_rejected(b"public import Aeneas", 0);
}

#[test]
fn a_file_without_the_aeneas_import_is_rejected_and_kept() {
  assert_rejected(b"module\nopen Aeneas\n", 0);
  assert_rejected(b"", 0);
}

#[test]
fn only_a_line_equal_to_the_aeneas_import_counts() {
  assert_rejected(
    b"module\n public import Aeneas\npublic import Aeneas \npublic import Aeneas\r\npublic import Aeneas.Std\n-- public import Aeneas\n",
    0,
  );
}

#[test]
fn a_file_with_two_separate_aeneas_imports_is_rejected_and_kept() {
  assert_rejected(b"module\npublic import Aeneas\nopen Aeneas\npublic import Aeneas\n", 2);
}

/// Matches do not overlap, and two adjacent lines share a newline, so they count as one. Aeneas never writes the
/// import twice, and `check-generated` compares every byte of the result with the committed file.
#[test]
fn two_adjacent_aeneas_imports_count_as_one() {
  assert_imported(
    b"module\npublic import Aeneas\npublic import Aeneas\n",
    b"module\npublic import Aeneas\npublic import FraktoryVerification.Generated.FraktoryDomain\npublic import Aeneas\n",
  );
}

#[test]
fn a_missing_file_fails() {
  let missing = env::temp_dir().join(format!("xtask-import-domain-{}-missing.lean", std::process::id()));
  let output =
    Command::new(env!("CARGO_BIN_EXE_xtask")).arg("import-domain").arg(&missing).output().expect("run import-domain");
  assert_eq!(output.status.code(), Some(1));
  assert!(!missing.exists());
}
