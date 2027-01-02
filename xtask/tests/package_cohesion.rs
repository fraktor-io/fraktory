//! Integration tests of `cargo xtask package-cohesion` in this repository and in temporary ones.
//!
//! This repository has to pass, so the limits hold for every commit that `Workspace tests` checks.

use std::{
  env, fs,
  io::{pipe, PipeWriter},
  path::{Path, PathBuf},
  process::{Command, Output},
  slice,
};
#[cfg(unix)]
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

use xtask_testkit::{direct, write_executable};

const USAGE: &str = "cargo xtask package-cohesion [--root <dir>] [--rev <git-rev>]";
/// One Rust source for each root, without which the inventory has a gap.
const ENTRIES: [&str; 3] = ["crates/demo/src/lib.rs", "tools/demo/src/lib.rs", "xtask/src/main.rs"];
/// The variables that choose the repository of git, with the path that each one holds in a repository.
const GIT_VARIABLES: [(&str, &str); 6] = [
  ("GIT_DIR", ".git"),
  ("GIT_WORK_TREE", "."),
  ("GIT_INDEX_FILE", ".git/index"),
  ("GIT_COMMON_DIR", ".git"),
  ("GIT_OBJECT_DIRECTORY", ".git/objects"),
  ("GIT_ALTERNATE_OBJECT_DIRECTORIES", ".git/objects"),
];

struct TempDir(PathBuf);

impl Drop for TempDir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

impl TempDir {
  fn new(name: &str) -> Self {
    let dir = env::temp_dir().join(format!("xtask-package-cohesion-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    Self(dir)
  }

  /// A repository whose only commit holds `files`.
  fn repository(name: &str, files: &[String]) -> Self {
    let repo = Self::new(name);
    repo.git(&["init", "-q", "-b", "main"]);
    repo.write(files);
    repo.commit();
    repo
  }

  fn write(&self, files: &[String]) {
    for file in files {
      let path = self.0.join(file);
      fs::create_dir_all(path.parent().expect("parent")).expect("create directory");
      fs::write(path, "").expect("write file");
    }
  }

  fn commit(&self) -> String {
    self.git(&["add", "-A"]);
    self.git(&["-c", "user.name=test", "-c", "user.email=test@example.com", "commit", "-q", "-m", "change"]);
    self.git(&["rev-parse", "HEAD"])
  }

  fn git(&self, args: &[&str]) -> String {
    let mut command = Command::new("git");
    without_git_variables(&mut command).env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1");
    let output = command.args(args).current_dir(&self.0).output().expect("git runs");
    assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8(output.stdout).expect("git prints UTF-8").trim().to_owned()
  }
}

/// A hook of git sets these variables, and they would point git to another repository.
fn without_git_variables(command: &mut Command) -> &mut Command {
  for (name, _) in GIT_VARIABLES {
    command.env_remove(name);
  }
  command
}

fn check_with(dir: &Path, args: &[&str], setup: impl FnOnce(&mut Command)) -> Output {
  direct(Path::new(env!("CARGO_BIN_EXE_xtask")), |command| {
    without_git_variables(command).arg("package-cohesion").args(args).current_dir(dir);
    setup(command);
    command.output().expect("xtask runs")
  })
}

fn check(dir: &Path, args: &[&str]) -> Output {
  check_with(dir, args, |_| {})
}

/// Runs the command with one variable of git, as a hook of git does.
fn check_in_hook(dir: &Path, args: &[&str], name: &str, value: &Path) -> Output {
  check_with(dir, args, |command| {
    command.env(name, value);
  })
}

/// A pipe that fails every write, because nobody reads it.
fn closed_pipe() -> PipeWriter {
  let (reader, writer) = pipe().expect("create a pipe");
  drop(reader);
  writer
}

fn stdout(output: &Output) -> String {
  String::from_utf8(output.stdout.clone()).expect("the report is UTF-8")
}

fn stderr(output: &Output) -> String {
  String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_passes(output: &Output) {
  assert_eq!(output.status.code(), Some(0), "{output:?}");
  assert_eq!(stdout(output).lines().count(), 1, "{output:?}");
}

/// The command found exactly `expected`: the directory, the prefix if any, the count, and the limit of each violation,
/// with all of its files.
fn assert_finds(output: &Output, expected: &[(&[&str], &[String])]) {
  assert_eq!(output.status.code(), Some(1), "{output:?}");
  let report = stdout(output);
  let mut found: Vec<(Vec<&str>, Vec<String>)> = Vec::new();
  for line in report.lines().skip(1) {
    match line.strip_prefix("  ") {
      | Some(member) => found.last_mut().expect("a violation comes before its files").1.push(member.to_owned()),
      | None => {
        let words = line.split(|c: char| !(c.is_ascii_alphanumeric() || "/_".contains(c)));
        found.push((words.filter(|word| !word.is_empty()).collect(), Vec::new()));
      },
    }
  }
  let expected: Vec<_> = expected.iter().map(|(facts, members)| (facts.to_vec(), members.to_vec())).collect();
  assert_eq!(found, expected, "{report}");
}

/// The command stopped without a verdict, and said why on standard error only.
fn assert_stops(output: &Output, reason: &str) {
  assert_eq!(output.status.code(), Some(2), "{output:?}");
  assert!(output.stdout.is_empty(), "{output:?}");
  assert!(stderr(output).contains(reason), "{reason}: {output:?}");
}

/// `directory/<stem>a.rs`, `directory/<stem>b.rs`, and so on.
fn sources(directory: &str, stem: &str, count: u8) -> Vec<String> {
  (b'a'..).take(count.into()).map(|letter| format!("{directory}/{stem}{}.rs", char::from(letter))).collect()
}

fn with_entries(files: &[Vec<String>]) -> Vec<String> {
  ENTRIES.map(str::to_owned).into_iter().chain(files.concat()).collect()
}

fn repo_root() -> &'static Path {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root")
}

#[test]
fn this_repository_passes_from_any_directory() {
  let from_root = check(repo_root(), &[]);
  assert_passes(&from_root);
  for directory in ["xtask", "xtask/src", "docs"] {
    let output = check(&repo_root().join(directory), &[]);
    assert_passes(&output);
    assert_eq!(stdout(&output), stdout(&from_root), "{directory}");
  }
}

#[test]
fn a_repository_at_the_limits_passes_from_any_directory() {
  let repo = TempDir::repository(
    "limits",
    &with_entries(&[
      sources("crates/demo/src", "leaf", 20),
      sources("crates/demo/src/child", "leaf", 1),
      sources("tools/demo/src", "foo_", 5),
      sources("crates/group/role/src", "leaf", 15),
      sources("crates/group/role/src", "foo_", 5),
    ]),
  );
  let from_root = check(&repo.0, &[]);
  assert_passes(&from_root);
  let from_child = check(&repo.0.join("xtask/src"), &[]);
  assert_passes(&from_child);
  assert_eq!(stdout(&from_child), stdout(&from_root));
}

#[test]
fn twenty_one_leaves_fail_in_every_root_with_all_their_files() {
  for (name, directory) in [
    ("crates", "crates/demo/src"),
    ("tools", "tools/demo/src"),
    ("xtask", "xtask/src"),
    ("role", "crates/group/role/src"),
  ] {
    let leaves = sources(directory, "leaf", 21);
    let repo = TempDir::repository(&format!("leaves-{name}"), &with_entries(slice::from_ref(&leaves)));
    assert_finds(&check(&repo.0, &[]), &[(&[directory, "21", "20"], &leaves)]);
  }
}

#[test]
fn six_files_with_one_prefix_fail_with_the_parent_among_them() {
  for (name, directory) in [("package", "crates/demo/src"), ("role", "crates/group/role/src")] {
    let members = [vec![format!("{directory}/foo.rs")], sources(directory, "foo_", 5)].concat();
    let child = sources(&format!("{directory}/foo"), "leaf", 1);
    let repo = TempDir::repository(&format!("prefix-{name}"), &with_entries(&[members.clone(), child]));
    assert_finds(&check(&repo.0, &[]), &[(&[directory, "foo", "6", "5"], &members)]);
  }
}

#[test]
fn a_file_counts_for_each_of_its_prefixes() {
  let members = sources("crates/demo/src", "foo_bar_", 6);
  let repo = TempDir::repository("prefixes", &with_entries(slice::from_ref(&members)));
  assert_finds(
    &check(&repo.0, &[]),
    &[(&["crates/demo/src", "foo", "6", "5"], &members), (&["crates/demo/src", "foo_bar", "6", "5"], &members)],
  );
}

#[test]
fn a_violation_is_the_same_from_a_subdirectory_and_through_root() {
  let leaves = sources("crates/demo/src", "leaf", 21);
  let repo = TempDir::repository("subdirectory", &with_entries(slice::from_ref(&leaves)));
  let elsewhere = TempDir::new("elsewhere");
  let child = repo.0.join("xtask/src");
  let root = repo.0.to_str().expect("UTF-8");
  for (dir, args) in [
    (&child, &[] as &[&str]),
    (&elsewhere.0, &["--root", root]),
    (&elsewhere.0, &["--root", child.to_str().expect("UTF-8")]),
  ] {
    assert_finds(&check(dir, args), &[(&["crates/demo/src", "21", "20"], &leaves)]);
  }
}

#[test]
fn a_variable_of_git_does_not_replace_the_given_root() {
  let leaves = sources("crates/demo/src", "leaf", 21);
  let violating = TempDir::repository("given-root", &with_entries(slice::from_ref(&leaves)));
  let passing = TempDir::repository("given-root-other", &with_entries(&[]));
  let root = violating.0.to_str().expect("UTF-8");
  for (name, path) in GIT_VARIABLES {
    let output = check_in_hook(&passing.0, &["--root", root], name, &passing.0.join(path));
    assert_finds(&output, &[(&["crates/demo/src", "21", "20"], &leaves)]);
  }
}

#[test]
fn a_variable_of_git_does_not_replace_the_default_root() {
  let leaves = sources("crates/demo/src", "leaf", 21);
  let violating = TempDir::repository("default-root", &with_entries(slice::from_ref(&leaves)));
  let passing = TempDir::repository("default-root-other", &with_entries(&[]));
  for (name, path) in GIT_VARIABLES {
    let output = check_in_hook(&violating.0, &[], name, &passing.0.join(path));
    assert_finds(&output, &[(&["crates/demo/src", "21", "20"], &leaves)]);
  }
}

#[test]
fn a_linked_worktree_is_checked_at_its_own_commit_in_a_hook() {
  let leaves = sources("crates/demo/src", "leaf", 21);
  let main = TempDir::repository("main-worktree", &with_entries(&[]));
  let linked = TempDir::new("linked-worktree");
  let linked_root = linked.0.to_str().expect("UTF-8");
  main.git(&["worktree", "add", "-q", "-b", "linked", linked_root]);
  linked.write(&leaves);
  linked.commit();

  let main_git_dir = main.0.join(".git");
  for args in [&[] as &[&str], &["--root", linked_root]] {
    let output = check_in_hook(&linked.0, args, "GIT_DIR", &main_git_dir);
    assert_finds(&output, &[(&["crates/demo/src", "21", "20"], &leaves)]);
  }
  let linked_git_dir = PathBuf::from(linked.git(&["rev-parse", "--absolute-git-dir"]));
  assert_ne!(linked_git_dir, main_git_dir);
  let main_root = main.0.to_str().expect("UTF-8");
  for (dir, args) in [(&main, &[] as &[&str]), (&linked, &["--root", main_root])] {
    assert_passes(&check_in_hook(&dir.0, args, "GIT_DIR", &linked_git_dir));
  }
}

#[test]
fn a_line_break_in_a_name_neither_splits_the_path_nor_the_report() {
  let mut leaves = sources("crates/demo/src", "leaf", 21);
  leaves[0] = "crates/demo/src/a\nb.rs".to_owned();
  let repo = TempDir::repository("line-break", &with_entries(slice::from_ref(&leaves)));
  leaves[0] = r"crates/demo/src/a\nb.rs".to_owned();
  assert_finds(&check(&repo.0, &[]), &[(&["crates/demo/src", "21", "20"], &leaves)]);
}

#[test]
fn only_the_commit_counts_and_not_the_working_tree() {
  let leaves = sources("crates/demo/src", "leaf", 21);
  let repo = TempDir::repository("revisions", &with_entries(&[]));
  repo.write(&leaves);
  assert_passes(&check(&repo.0, &["--rev", "HEAD"]));
  repo.git(&["add", "-A"]);
  assert_passes(&check(&repo.0, &["--rev", "HEAD"]));

  let violating = repo.commit();
  fs::remove_file(repo.0.join(&leaves[0])).expect("remove a leaf");
  assert_finds(&check(&repo.0, &[]), &[(&["crates/demo/src", "21", "20"], &leaves)]);
  repo.commit();
  assert_passes(&check(&repo.0, &[]));
  assert_finds(&check(&repo.0, &["--rev", &violating]), &[(&["crates/demo/src", "21", "20"], &leaves)]);
}

#[test]
fn a_gap_in_the_inventory_is_not_a_verdict() {
  for (index, root) in ["crates/", "tools/", "xtask/"].into_iter().enumerate() {
    let others: Vec<String> = ENTRIES.iter().filter(|entry| !entry.starts_with(root)).map(|&e| e.to_owned()).collect();
    let missing = TempDir::repository(&format!("missing-{index}"), &others);
    assert_stops(&check(&missing.0, &[]), root);

    let no_source = [others, vec![format!("{root}demo/Cargo.toml"), format!("{root}demo/src/notes.md")]].concat();
    let no_source = TempDir::repository(&format!("no-source-{index}"), &no_source);
    assert_stops(&check(&no_source.0, &[]), root);
  }
}

#[test]
fn a_wrong_argument_stops_with_the_usage() {
  let repo = TempDir::repository("arguments", &with_entries(&[]));
  let cases: [&[&str]; 14] = [
    &["--rev", "--full-tree"],
    &["--rev", "-r"],
    &["--rev", "-"],
    &["--rev"],
    &["--root"],
    &["--rev", ""],
    &["--root", ""],
    &["--rev", "HEAD", "--rev", "HEAD"],
    &["--root", ".", "--root", "."],
    &["--root", ".", "--rev"],
    &["--working-tree"],
    &["--rev=HEAD"],
    &["HEAD"],
    &[""],
  ];
  for args in cases {
    assert_stops(&check(&repo.0, args), USAGE);
  }
}

#[test]
fn a_failure_of_git_is_not_a_verdict() {
  let repo = TempDir::repository("git", &with_entries(&[]));
  let outside = TempDir::new("outside");
  assert_passes(&check(&repo.0, &[]));
  for output in [
    check(&repo.0, &["--rev", "no-such-revision"]),
    check(&repo.0, &["--root", "no-such-directory"]),
    check(&outside.0, &[]),
    check_with(&repo.0, &[], |command| {
      command.env("PATH", &outside.0);
    }),
  ] {
    assert_stops(&output, "git");
    assert!(!stderr(&output).contains(USAGE), "{output:?}");
  }
}

#[test]
fn a_list_that_git_cuts_short_is_not_a_verdict() {
  let bin = TempDir::new("cut-short");
  let printed = format!("{}\\0", ENTRIES.join("\\0"));
  for (status, expected) in [(0, 0), (1, 2)] {
    write_executable(&bin.0.join("git"), format!("#!/bin/sh\nprintf '{printed}'\nexit {status}\n"));
    let output = check_with(&bin.0, &[], |command| {
      command.env("PATH", &bin.0);
    });
    assert_eq!(output.status.code(), Some(expected), "{output:?}");
  }
}

#[test]
fn a_report_that_nobody_can_read_is_not_a_verdict() {
  let repo = TempDir::repository("closed-output", &with_entries(&[sources("crates/demo/src", "leaf", 21)]));
  assert_stops(
    &check_with(&repo.0, &[], |command| {
      command.stdout(closed_pipe());
    }),
    "package-cohesion",
  );
}

#[test]
fn a_reason_that_nobody_can_read_does_not_change_the_exit_code() {
  let repo = TempDir::repository("closed-error", &with_entries(&[sources("crates/demo/src", "leaf", 21)]));
  let gap = TempDir::repository("closed-error-gap", &[ENTRIES[0].to_owned()]);
  for (dir, args) in [(&repo, &["--rev"] as &[&str]), (&repo, &["--rev", "no-such-revision"]), (&gap, &[])] {
    let output = check_with(&dir.0, args, |command| {
      command.stderr(closed_pipe());
    });
    assert_eq!(output.status.code(), Some(2), "{args:?}: {output:?}");
    assert!(output.stdout.is_empty(), "{args:?}: {output:?}");
  }
  let output = check_with(&repo.0, &[], |command| {
    command.stdout(closed_pipe()).stderr(closed_pipe());
  });
  assert_eq!(output.status.code(), Some(2), "{output:?}");
}

#[cfg(unix)]
#[test]
fn an_argument_that_is_not_utf8_stops_with_the_usage() {
  let repo = TempDir::repository("bytes", &with_entries(&[]));
  let cases: [&[&[u8]]; 5] =
    [&[b"--rev", b"\xff"], &[b"--rev", b"HEAD\xff"], &[b"--\xff"], &[b"--\xff", b"HEAD"], &[b"\xff"]];
  for args in cases {
    let output = check_with(&repo.0, &[], |command| {
      command.args(args.iter().map(|arg| OsStr::from_bytes(arg)));
    });
    assert_stops(&output, USAGE);
  }
}

#[cfg(unix)]
#[test]
fn a_root_that_is_not_utf8_reaches_git_unchanged() {
  let repo = TempDir::repository("bytes-root", &with_entries(&[]));
  let root = b"no-such-\xff";
  let output = check_with(&repo.0, &["--root"], |command| {
    command.arg(OsStr::from_bytes(root));
  });
  assert_stops(&output, "git ls-tree");
  assert!(!stderr(&output).contains(USAGE), "{output:?}");
  assert!(output.stderr.windows(root.len()).any(|bytes| bytes == root), "{output:?}");
}
