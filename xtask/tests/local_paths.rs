//! Integration tests of `cargo xtask check-local-paths` in a temporary repository.
//!
//! The command reads this file too, so a rejected path is always joined at run time.

use std::{
  env, fs,
  path::{Path, PathBuf},
  process::{Command, Output},
};

const NAME: &str = "somebody";
const HOMES: [&str; 4] = ["/Users/", "/home/", "C:\\Users\\", "C:/Users/"];

struct Repo(PathBuf);

impl Drop for Repo {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

impl Repo {
  fn new(name: &str) -> Self {
    let dir = env::temp_dir().join(format!("xtask-local-paths-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let repo = Self(dir);
    repo.write("xtask/Cargo.toml", b"[package]\nname = \"xtask\"\n");
    repo.git(&["init", "-q", "-b", "main"]);
    repo
  }

  fn write(&self, file: &str, content: &[u8]) {
    let path = self.0.join(file);
    fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
    fs::write(path, content).expect("write");
  }

  fn command(&self, program: &str) -> Command {
    let mut command = Command::new(program);
    command.current_dir(&self.0).env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1");
    command
  }

  fn git(&self, args: &[&str]) {
    assert!(self.command("git").args(args).status().expect("git runs").success(), "git {args:?}");
  }

  /// Tracks every file and runs the check.
  fn check(&self) -> Output {
    self.git(&["add", "-A"]);
    self.command(env!("CARGO_BIN_EXE_xtask")).arg("check-local-paths").output().expect("xtask runs")
  }
}

fn home(prefix: &str) -> String {
  [prefix, NAME].concat()
}

fn stdout(output: &Output) -> String {
  String::from_utf8_lossy(&output.stdout).into_owned()
}

/// The command failed, named exactly `lines`, and showed neither the user name nor a home directory.
fn assert_found(output: &Output, lines: &[&str]) {
  let out = stdout(output);
  let err = String::from_utf8_lossy(&output.stderr);
  assert_eq!(output.status.code(), Some(1), "{out}{err}");
  let found: Vec<&str> = out.lines().filter(|line| !line.starts_with("check-local-paths: ")).collect();
  assert_eq!(found, lines);
  for text in [&*out, &*err] {
    assert!(!text.contains(NAME), "{text}");
    assert!(HOMES.iter().all(|prefix| !text.contains(prefix)), "{text}");
  }
}

#[test]
fn a_home_of_each_os_fails_with_only_the_file_and_the_line() {
  for (index, prefix) in HOMES.into_iter().enumerate() {
    let repo = Repo::new(&format!("os-{index}"));
    repo.write("docs/a.md", format!("first\r\nsecond\r\nsee {}/src here\r\n", home(prefix)).as_bytes());
    assert_found(&repo.check(), &["docs/a.md:3"]);
  }
}

#[test]
fn every_line_of_every_file_is_reported() {
  let repo = Repo::new("many");
  repo.write("a.toml", format!("{0}\nok\n{0}", home(HOMES[0])).as_bytes());
  repo.write("b.rs", format!("\n{}\n", home(HOMES[1])).as_bytes());
  assert_found(&repo.check(), &["a.toml:1", "a.toml:3", "b.rs:2"]);
}

#[test]
fn placeholders_and_runner_users_pass() {
  let repo = Repo::new("allowed");
  let mut text = String::new();
  for prefix in HOMES {
    for name in ["<user>", "user", "username", "example", "runner", "runneradmin"] {
      text.push_str(&format!("`{prefix}{name}/work`\n"));
    }
  }
  repo.write("a.md", text.as_bytes());
  let out = repo.check();
  assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
}

#[test]
fn files_are_checked_whatever_their_name_is() {
  let repo = Repo::new("names");
  let text = home(HOMES[0]);
  for file in ["Makefile", ".hidden", "a.unknown", "日本語 の 名前"] {
    repo.write(file, text.as_bytes());
  }
  repo.write("latin1.txt", &[&[0xE9, b'\n'], text.as_bytes()].concat());
  assert_found(&repo.check(), &[".hidden:1", "Makefile:1", "a.unknown:1", "latin1.txt:2", "日本語 の 名前:1"]);
}

#[test]
fn binary_and_untracked_files_are_skipped() {
  let repo = Repo::new("binary");
  repo.write("image.bin", format!("\0{}", home(HOMES[0])).as_bytes());
  repo.write(".gitignore", b"/mise.local.toml\n");
  repo.write("mise.local.toml", home(HOMES[0]).as_bytes());
  let out = repo.check();
  assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
}

#[cfg(unix)]
#[test]
fn the_target_of_a_symbolic_link_is_checked() {
  let repo = Repo::new("link");
  std::os::unix::fs::symlink(home(HOMES[0]), repo.0.join("link")).expect("symlink");
  assert_found(&repo.check(), &["link:1"]);
}

#[test]
fn an_unreadable_repository_fails_closed() {
  let repo = Repo::new("missing");
  repo.write("gone.md", b"text\n");
  repo.git(&["add", "-A"]);
  fs::remove_file(repo.0.join("gone.md")).expect("remove");
  let out = repo.command(env!("CARGO_BIN_EXE_xtask")).arg("check-local-paths").output().expect("xtask runs");
  assert_eq!(out.status.code(), Some(2), "{}", stdout(&out));
}

#[test]
fn arguments_are_rejected() {
  let repo = Repo::new("args");
  let out = repo.command(env!("CARGO_BIN_EXE_xtask")).args(["check-local-paths", "a.md"]).output().expect("xtask runs");
  assert_eq!(out.status.code(), Some(2));
}

/// The step runs in the job that `Fraktory CI Gate` requires, on every event, and before the tests whose outcome the
/// gate reads.
#[test]
fn ci_runs_the_check_in_the_required_job() {
  let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("root");
  let ci = fs::read_to_string(root.join(".github/workflows/ci.yml")).expect("read ci.yml");
  let job = &ci[ci.find("\n  check:\n").expect("check job")..ci.find("\n  quint:\n").expect("quint job")];
  let at = job.find("- name: Local home paths\n").expect("step");
  assert!(at < job.find("id: workspace_tests").expect("workspace tests"));
  let step = job[at..].split("\n      - ").next().expect("step");
  assert!(step.contains("run: cargo xtask check-local-paths"), "{step}");
  assert!(!step.contains("if:") && !step.contains("continue-on-error"), "{step}");
}
