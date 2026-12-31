//! Integration tests of `xtask check` with `cargo`, `bash`, and `node` replaced by stubs on `PATH`.

use std::{
  env, fs,
  os::unix::fs::PermissionsExt,
  path::{Path, PathBuf},
  process::{Command, Output},
};

const PRE_PUSH_HOOK: &str = "#!/bin/sh\n# FRAKTORY_ALLOW_PUSH_TO_MAIN\nexit 0\n";
const COMMIT_MSG_HOOK: &str = "#!/bin/sh\n# commit-msg\nexit 0\n";

const STUB: &str = r#"#!/bin/sh
name=$(basename "$0")
printf '%s %s\n' "$name" "$*" >> "$LOG_FILE"
if [ "$name $1" = "$FAIL_STEP" ]; then
  exit 17
fi
exit 0
"#;

struct Sandbox {
  dir: PathBuf,
  repo: PathBuf,
  bin: PathBuf,
  log: PathBuf,
}

impl Drop for Sandbox {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.dir);
  }
}

fn write_executable(path: &Path, body: &str) {
  fs::write(path, body).expect("write executable");
  fs::set_permissions(path, fs::Permissions::from_mode(0o755)).expect("chmod executable");
}

fn git(repo: &Path, args: &[&str]) {
  let status = Command::new("git")
    .args(args)
    .current_dir(repo)
    .env("GIT_CONFIG_GLOBAL", "/dev/null")
    .env("GIT_CONFIG_NOSYSTEM", "1")
    .status()
    .expect("git runs");
  assert!(status.success(), "git {args:?} failed");
}

impl Sandbox {
  fn new(name: &str) -> Self {
    let dir = env::temp_dir().join(format!("xtask-check-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let repo = dir.join("repo");
    let bin = dir.join("bin");
    fs::create_dir_all(repo.join("xtask")).expect("mkdir xtask");
    fs::create_dir_all(repo.join(".githooks")).expect("mkdir .githooks");
    fs::create_dir_all(&bin).expect("mkdir bin");
    fs::write(repo.join("xtask/Cargo.toml"), "[package]\nname = \"xtask\"\n").expect("write xtask/Cargo.toml");
    write_executable(&repo.join(".githooks/pre-push"), PRE_PUSH_HOOK);
    write_executable(&repo.join(".githooks/commit-msg"), COMMIT_MSG_HOOK);
    git(&repo, &["init", "-q", "-b", "main"]);
    for stub in ["cargo", "bash", "node"] {
      write_executable(&bin.join(stub), STUB);
    }
    let log = dir.join("calls.log");
    Self { dir, repo, bin, log }
  }

  fn install_hooks(&self) {
    self.install_pre_push(PRE_PUSH_HOOK);
    self.install_commit_msg(COMMIT_MSG_HOOK);
  }

  fn install_pre_push(&self, body: &str) {
    write_executable(&self.repo.join(".git/hooks/pre-push"), body);
  }

  fn install_commit_msg(&self, body: &str) {
    write_executable(&self.repo.join(".git/hooks/commit-msg"), body);
  }

  fn run(&self, args: &[&str], fail_step: &str) -> Output {
    let path = format!("{}:{}", self.bin.display(), env::var("PATH").unwrap_or_default());
    Command::new(env!("CARGO_BIN_EXE_xtask"))
      .arg("check")
      .args(args)
      .current_dir(&self.repo)
      .env("PATH", path)
      .env("LOG_FILE", &self.log)
      .env("FAIL_STEP", fail_step)
      .env("GIT_CONFIG_GLOBAL", "/dev/null")
      .env("GIT_CONFIG_NOSYSTEM", "1")
      .output()
      .expect("xtask runs")
  }

  fn calls(&self) -> String {
    fs::read_to_string(&self.log).unwrap_or_default()
  }
}

fn stderr(output: &Output) -> String {
  String::from_utf8_lossy(&output.stderr).into_owned()
}

#[test]
fn runs_the_light_checks_directly_in_order() {
  let sandbox = Sandbox::new("order");
  sandbox.install_hooks();
  let out = sandbox.run(&[], "");
  assert!(out.status.success(), "stderr: {}", stderr(&out));
  assert_eq!(
    sandbox.calls(),
    "cargo fmt --all --check\n\
     cargo clippy --workspace --all-targets --locked -- -D warnings\n\
     bash scripts/attractor-spec-sections.sh\n\
     node scripts/takt-generate.mjs --check\n"
  );
}

#[test]
fn stops_at_the_first_failing_check_and_forwards_its_exit_code() {
  let sandbox = Sandbox::new("fail");
  sandbox.install_hooks();
  let out = sandbox.run(&[], "cargo clippy");
  assert_eq!(out.status.code(), Some(17), "stderr: {}", stderr(&out));
  assert!(stderr(&out).contains("検査が失敗した（Clippy）"), "stderr: {}", stderr(&out));
  assert_eq!(
    sandbox.calls(),
    "cargo fmt --all --check\ncargo clippy --workspace --all-targets --locked -- -D warnings\n"
  );
}

#[test]
fn a_local_home_path_fails_after_the_other_checks() {
  let sandbox = Sandbox::new("home");
  sandbox.install_hooks();
  fs::write(sandbox.repo.join("notes"), ["/home/", "somebody"].concat()).expect("write notes");
  git(&sandbox.repo, &["add", "notes"]);
  let out = sandbox.run(&[], "");
  assert_eq!(out.status.code(), Some(1), "stderr: {}", stderr(&out));
  assert!(String::from_utf8_lossy(&out.stdout).contains("notes:1\n"));
  assert_eq!(sandbox.calls().lines().count(), 4, "the other checks ran: {}", sandbox.calls());
}

#[test]
fn rejects_any_argument_before_running_checks() {
  let sandbox = Sandbox::new("args");
  sandbox.install_hooks();
  for args in [&["--pre-push"][..], &["--phase1"], &["--all"], &["--base", "main"], &["--priority", "bug:#1"]] {
    let out = sandbox.run(args, "");
    assert_eq!(out.status.code(), Some(2), "{args:?} stderr: {}", stderr(&out));
  }
  assert!(sandbox.calls().is_empty(), "no check may run with rejected arguments");
}

#[test]
fn rejects_a_missing_or_outdated_pre_push_hook() {
  let sandbox = Sandbox::new("pre-push-hook");
  sandbox.install_commit_msg(COMMIT_MSG_HOOK);
  let missing = sandbox.run(&[], "");
  assert_eq!(missing.status.code(), Some(2), "stderr: {}", stderr(&missing));
  assert!(stderr(&missing).contains("pre-push"), "stderr: {}", stderr(&missing));
  assert!(stderr(&missing).contains("mise run install-hooks"), "stderr: {}", stderr(&missing));

  sandbox.install_pre_push("#!/bin/sh\n# FRAKTORY_ALLOW_PUSH_TO_MAIN\ncargo xtask check --pre-push\n");
  let outdated = sandbox.run(&[], "");
  assert_eq!(outdated.status.code(), Some(2), "stderr: {}", stderr(&outdated));
  assert!(stderr(&outdated).contains("pre-push"), "stderr: {}", stderr(&outdated));
  assert!(stderr(&outdated).contains("mise run install-hooks"), "stderr: {}", stderr(&outdated));
  assert!(sandbox.calls().is_empty(), "no check may run without the current hook");
}

#[test]
fn rejects_a_missing_outdated_or_non_executable_commit_msg_hook() {
  let sandbox = Sandbox::new("commit-msg-hook");
  sandbox.install_pre_push(PRE_PUSH_HOOK);

  let missing = sandbox.run(&[], "");
  assert_eq!(missing.status.code(), Some(2), "stderr: {}", stderr(&missing));
  assert!(stderr(&missing).contains("commit-msg"), "stderr: {}", stderr(&missing));
  assert!(stderr(&missing).contains("mise run install-hooks"), "stderr: {}", stderr(&missing));

  sandbox.install_commit_msg("#!/bin/sh\n# outdated commit-msg\nexit 0\n");
  let outdated = sandbox.run(&[], "");
  assert_eq!(outdated.status.code(), Some(2), "stderr: {}", stderr(&outdated));
  assert!(stderr(&outdated).contains("commit-msg"), "stderr: {}", stderr(&outdated));
  assert!(stderr(&outdated).contains("mise run install-hooks"), "stderr: {}", stderr(&outdated));

  sandbox.install_commit_msg(COMMIT_MSG_HOOK);
  for mode in [0o644, 0o641] {
    fs::set_permissions(sandbox.repo.join(".git/hooks/commit-msg"), fs::Permissions::from_mode(mode))
      .expect("chmod non-owner-executable");
    let non_exec = sandbox.run(&[], "");
    assert_eq!(non_exec.status.code(), Some(2), "mode {mode:o} stderr: {}", stderr(&non_exec));
    assert!(stderr(&non_exec).contains("commit-msg"), "mode {mode:o} stderr: {}", stderr(&non_exec));
    assert!(stderr(&non_exec).contains("mise run install-hooks"), "mode {mode:o} stderr: {}", stderr(&non_exec));
  }
  assert!(sandbox.calls().is_empty(), "no check may run without the current commit-msg hook");
}

#[test]
fn checks_both_hooks_when_core_hooks_path_is_configured() {
  let sandbox = Sandbox::new("core-hooks-path");
  let custom = sandbox.repo.join("custom-hooks");
  fs::create_dir_all(&custom).expect("mkdir custom-hooks");
  git(&sandbox.repo, &["config", "core.hooksPath", "custom-hooks"]);

  write_executable(&custom.join("pre-push"), PRE_PUSH_HOOK);
  let missing_commit_msg = sandbox.run(&[], "");
  assert_eq!(missing_commit_msg.status.code(), Some(2), "stderr: {}", stderr(&missing_commit_msg));
  assert!(stderr(&missing_commit_msg).contains("commit-msg"), "stderr: {}", stderr(&missing_commit_msg));
  assert!(
    stderr(&missing_commit_msg).contains("git config --unset core.hooksPath && mise run install-hooks"),
    "stderr: {}",
    stderr(&missing_commit_msg)
  );
  assert!(sandbox.calls().is_empty(), "no check may run with missing commit-msg under core.hooksPath");

  write_executable(&custom.join("commit-msg"), COMMIT_MSG_HOOK);
  let ok = sandbox.run(&[], "");
  assert!(ok.status.success(), "stderr: {}", stderr(&ok));

  let _ = fs::remove_file(&sandbox.log);
  write_executable(&custom.join("pre-push"), "#!/bin/sh\n# stale\n");
  let stale_pre_push = sandbox.run(&[], "");
  assert_eq!(stale_pre_push.status.code(), Some(2), "stderr: {}", stderr(&stale_pre_push));
  assert!(stderr(&stale_pre_push).contains("pre-push"), "stderr: {}", stderr(&stale_pre_push));
  assert!(
    stderr(&stale_pre_push).contains("git config --unset core.hooksPath && mise run install-hooks"),
    "stderr: {}",
    stderr(&stale_pre_push)
  );
  assert!(sandbox.calls().is_empty(), "no check may run with stale pre-push under core.hooksPath");

  let abs_hooks = sandbox.dir.join("abs-hooks");
  fs::create_dir_all(&abs_hooks).expect("mkdir abs-hooks");
  git(&sandbox.repo, &["config", "core.hooksPath", abs_hooks.to_str().expect("UTF-8 path")]);
  write_executable(&abs_hooks.join("pre-push"), PRE_PUSH_HOOK);
  write_executable(&abs_hooks.join("commit-msg"), COMMIT_MSG_HOOK);
  let abs_ok = sandbox.run(&[], "");
  assert!(abs_ok.status.success(), "abs core.hooksPath stderr: {}", stderr(&abs_ok));

  let _ = fs::remove_file(&sandbox.log);
  write_executable(&abs_hooks.join("commit-msg"), "#!/bin/sh\n# stale\n");
  let abs_stale = sandbox.run(&[], "");
  assert_eq!(abs_stale.status.code(), Some(2), "abs stale stderr: {}", stderr(&abs_stale));
  assert!(stderr(&abs_stale).contains("commit-msg"), "abs stale stderr: {}", stderr(&abs_stale));
  assert!(sandbox.calls().is_empty(), "no check may run with stale commit-msg under abs core.hooksPath");
}
