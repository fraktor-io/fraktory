//! Integration tests of `.githooks/commit-msg` (`cargo xtask commit-msg`) and `cargo xtask check-commits`.

use std::{
  env, fs,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex, PoisonError,
  },
};

static COUNTER: AtomicUsize = AtomicUsize::new(0);
/// Held while a hook runs, because every build of xtask replaces the program that another hook may be running.
static HOOK: Mutex<()> = Mutex::new(());

const GOOD: &str = "feat(ci): check commit messages\n\nReject the ones that break a rule.";
const EXEMPTION: &str = "ci: call the new command\n\nLean 対象外: thin-delegation-only | `xtask/src/main.rs:1` | 委譲だけを行うため | 代替検証: `xtask/tests/ci.rs`";
/// A message that breaks a rule, and the reason that is shown for it.
const BAD: [(&str, &str); 5] = [
  ("feat: コミットを検査する", "日本語の文字があります"),
  ("check commit messages", "Conventional Commits の形"),
  ("takt: add-node-id", "型が一覧にありません"),
  ("feat: add a check\n\nCo-Authored-By: A <a@example.com>", "Co-Authored-By は付けません"),
  ("feat: add a check\n\nGenerated with Claude Code", "AI の署名は付けません"),
];

struct Repo {
  dir: PathBuf,
}

impl Drop for Repo {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.dir);
  }
}

fn root() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

fn isolated(program: &str, dir: &Path) -> Command {
  let mut command = Command::new(program);
  command.current_dir(dir).env("GIT_CONFIG_GLOBAL", "/dev/null").env("GIT_CONFIG_NOSYSTEM", "1");
  for name in ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "FRAKTORY_TOOLS_WORKSPACE"] {
    command.env_remove(name);
  }
  command
}

fn text(output: &Output) -> String {
  format!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr))
}

impl Repo {
  /// A repository with one commit, whose message breaks the rules, and without hooks.
  fn new(name: &str) -> Self {
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = env::temp_dir().join(format!("xtask-commit-message-{}-{id}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create repository directory");
    let repo = Self { dir };
    repo.git(&["init", "-q", "-b", "main"]);
    repo.commit("基点");
    repo
  }

  fn command(&self, args: &[&str]) -> Command {
    let mut command = isolated("git", &self.dir);
    command
      .args(["-c", "user.name=test", "-c", "user.email=test@example.com", "-c", "commit.gpgsign=false"])
      .args(args);
    command
  }

  fn git(&self, args: &[&str]) -> String {
    let output = self.command(args).output().expect("git runs");
    assert!(output.status.success(), "git {args:?}: {}", text(&output));
    String::from_utf8_lossy(&output.stdout).trim().to_owned()
  }

  fn commit(&self, message: &str) -> String {
    self.git(&["commit", "-q", "--allow-empty", "-m", message]);
    self.git(&["rev-parse", "HEAD"])
  }

  fn install_hooks(&self) {
    let script = root().join("scripts/install-hooks.sh");
    let output = isolated(script.to_str().expect("UTF-8 path"), &self.dir).output().expect("install-hooks.sh runs");
    assert!(output.status.success(), "{}", text(&output));
  }

  /// Commits through the installed hook, which builds xtask in this workspace.
  fn hooked(&self, args: &[&str]) -> Output {
    self
      .command(&["commit", "--allow-empty"])
      .args(args)
      .env("FRAKTORY_TOOLS_WORKSPACE", root())
      .output()
      .expect("git commit runs")
  }

  fn check(&self, base: &str, head: &str) -> Output {
    isolated(env!("CARGO_BIN_EXE_xtask"), &self.dir).args(["check-commits", base, head]).output().expect("xtask runs")
  }
}

#[test]
fn hook_stops_each_kind_of_bad_message_and_passes_good_ones() {
  let _hook = HOOK.lock().unwrap_or_else(PoisonError::into_inner);
  let repo = Repo::new("hook");
  repo.install_hooks();
  for (message, reason) in BAD {
    let before = repo.git(&["rev-parse", "HEAD"]);
    let output = repo.hooked(&["-m", message]);
    assert!(!output.status.success(), "{message}: {}", text(&output));
    assert!(text(&output).contains(reason), "{message}: {}", text(&output));
    assert_eq!(repo.git(&["rev-parse", "HEAD"]), before, "{message}");
  }
  for message in [GOOD, EXEMPTION] {
    let output = repo.hooked(&["-m", message]);
    assert!(output.status.success(), "{message}: {}", text(&output));
  }
}

#[test]
fn hook_ignores_comments_the_verbose_diff_and_merges() {
  let _hook = HOOK.lock().unwrap_or_else(PoisonError::into_inner);
  let repo = Repo::new("editor");
  repo.install_hooks();
  fs::write(repo.dir.join("a.txt"), "日本語の差分\n").expect("write a.txt");
  repo.git(&["add", "a.txt"]);
  let editor =
    "sh -c 'printf \"feat: add a file\\n# 日本語のコメント\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let output = repo
    .command(&["commit", "-v"])
    .env("GIT_EDITOR", editor)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(output.status.success(), "{}", text(&output));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: add a file");

  repo.git(&["checkout", "-q", "-b", "topic", "HEAD~1"]);
  let merge = repo
    .command(&["merge", "--no-ff", "--no-edit", "main"])
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git merge runs");
  assert!(merge.status.success(), "{}", text(&merge));
}

#[test]
fn hook_passes_in_a_checkout_that_predates_the_rule() {
  let repo = Repo::new("old-branch");
  repo.install_hooks();
  repo.commit("決まりより前のブランチ");
}

#[test]
fn install_keeps_a_foreign_commit_msg_hook() {
  let repo = Repo::new("foreign");
  let hook = repo.dir.join(".git/hooks/commit-msg");
  fs::create_dir_all(hook.parent().expect("hooks directory")).expect("create hooks directory");
  fs::write(&hook, "#!/bin/sh\nexit 0\n").expect("write the foreign hook");
  let script = root().join("scripts/install-hooks.sh");
  let output = isolated(script.to_str().expect("UTF-8 path"), &repo.dir).output().expect("install-hooks.sh runs");
  assert!(!output.status.success());
  assert_eq!(fs::read_to_string(&hook).expect("read the foreign hook"), "#!/bin/sh\nexit 0\n");
  assert!(!repo.dir.join(".git/hooks/pre-push").exists(), "nothing is installed after a refusal");
}

#[test]
fn check_names_every_bad_commit_and_its_reason() {
  let repo = Repo::new("range");
  let base = repo.git(&["rev-parse", "HEAD"]);
  let good = repo.commit(GOOD);
  let bad = BAD.map(|(message, reason)| (repo.commit(message), reason));
  let head = repo.commit(EXEMPTION);

  let output = repo.check(&base, &head);
  assert_eq!(output.status.code(), Some(1), "{}", text(&output));
  let shown = text(&output);
  for (sha, reason) in bad {
    assert!(shown.lines().any(|line| line.contains(&sha) && line.contains(reason)), "{sha} {reason}: {shown}");
  }
  assert!(!shown.contains(&good) && !shown.contains(&head), "{shown}");
}

#[test]
fn check_passes_good_commits_and_skips_merges_and_the_base() {
  let repo = Repo::new("good");
  let base = repo.git(&["rev-parse", "HEAD"]);
  repo.git(&["checkout", "-q", "-b", "topic"]);
  repo.commit(GOOD);
  repo.git(&["checkout", "-q", "main"]);
  repo.commit("feat: advance main");
  repo.git(&["merge", "-q", "--no-ff", "-m", "Merge branch 'topic'", "topic"]);
  repo.commit(EXEMPTION);
  let output = repo.check(&base, "HEAD");
  assert!(output.status.success(), "{}", text(&output));
  assert!(text(&output).contains("3 件"), "{}", text(&output));
}

#[test]
fn check_fails_closed_without_a_readable_range() {
  let repo = Repo::new("closed");
  for (base, head) in
    [("", "HEAD"), ("HEAD", ""), ("--all", "HEAD"), ("0000000000000000000000000000000000000001", "HEAD")]
  {
    assert_eq!(repo.check(base, head).status.code(), Some(2), "{base:?} {head:?}");
  }
}

/// The step runs in the job that `Fraktory CI Gate` requires, and before the tests whose outcome the gate reads, so
/// that a bad message fails the required check.
#[test]
fn ci_checks_the_commits_of_pull_requests_and_merge_groups_before_the_tests() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).expect("read ci.yml");
  let job = &ci[ci.find("\n  check:\n").expect("check job")..ci.find("\n  quint:\n").expect("quint job")];
  let at = job.find("- name: Commit messages\n").expect("commit message step");
  assert!(at > job.find("id: pr_checkout").expect("checkout verification"), "the base comes from pr_checkout");
  assert!(at < job.find("id: workspace_tests").expect("workspace tests"), "the gate reads the outcome of the tests");
  let step = job[at..].split("\n      - ").next().expect("step");
  for part in [
    "if: ${{ github.event_name == 'pull_request' || github.event_name == 'merge_group' }}",
    "BASE_SHA: ${{ steps.pr_checkout.outputs.base || github.event.merge_group.base_sha }}",
    "HEAD_SHA: ${{ github.event.pull_request.head.sha || github.event.merge_group.head_sha }}",
    "run: cargo xtask check-commits \"$BASE_SHA\" \"$HEAD_SHA\"",
  ] {
    assert!(step.contains(part), "{part}: {step}");
  }
  assert!(!step.contains("continue-on-error"));
}
