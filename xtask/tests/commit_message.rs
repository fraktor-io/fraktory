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
fn hook_stops_comment_lines_kept_by_non_editor_commits_and_non_strip_modes() {
  let _hook = HOOK.lock().unwrap_or_else(PoisonError::into_inner);
  let repo = Repo::new("non-editor-comments");
  repo.install_hooks();

  let before = repo.git(&["rev-parse", "HEAD"]);
  let cases = [
    ("-m with # Japanese", "feat: ok\n\n# 日本語"),
    ("P1-1 fake guidance hint", "feat: ok\n\n# この設定は無視され、既定値になる\n# 日本語"),
    ("P1-2 non-comment scissors", "feat: ok\n\nnote ------------------------ >8 ------------------------\n日本語"),
    ("P1-2 fake comment scissors", "feat: ok\n\n# ------------------------ >8 ------------------------\n日本語"),
    ("P1-2 comment-only scissors EOF", "feat: ok\n\n# ------------------------ >8 ------------------------\n# 日本語"),
    (
      "P1-2 fake diff header after scissors",
      "feat: ok\n\n# ------------------------ >8 ------------------------\n# x\ndiff --git x\n日本語",
    ),
    (
      "P2 fake two-token diff header without meta line",
      "feat: ok\n\n# ------------------------ >8 ------------------------\n# x\ndiff --git foo bar\n日本語",
    ),
    (
      "P2 fake three-token diff header",
      "feat: ok\n\n# ------------------------ >8 ------------------------\n# x\ndiff --git a b c\nindex 0000000..1111111\n日本語",
    ),
    (
      "P2 unclosed quote diff header",
      "feat: ok\n\n# ------------------------ >8 ------------------------\n# x\ndiff --git \"a/unclosed\nindex 0000000..1111111\n日本語",
    ),
    (
      "P1 right-side unclosed quote diff header",
      "feat: ok\n\n# ------------------------ >8 ------------------------\ndiff --git a/x \"b/unclosed\nindex 0000000..1111111 100644\n日本語",
    ),
    (
      "P1 right-side unclosed quote with extra prefix token",
      "feat: ok\n\n# ------------------------ >8 ------------------------\ndiff --git a/x \"b/unclosed b/y\nindex 0000000..1111111 100644\n日本語",
    ),
  ];
  for (label, message) in cases {
    let output = repo.hooked(&["-m", message]);
    assert!(!output.status.success(), "{label} must fail: {}", text(&output));
    assert!(text(&output).contains("日本語の文字があります"), "{label}: {}", text(&output));
    assert_eq!(repo.git(&["rev-parse", "HEAD"]), before, "{label}");
  }

  let msg_file = repo.dir.join("msg.txt");
  fs::write(&msg_file, "feat: ok\n\n# 日本語\n").expect("write msg.txt");
  let dash_f = repo.hooked(&["-F", msg_file.to_str().expect("UTF-8 path")]);
  assert!(!dash_f.status.success(), "-F with # Japanese must fail: {}", text(&dash_f));
  assert!(text(&dash_f).contains("日本語の文字があります"), "{}", text(&dash_f));
  assert_eq!(repo.git(&["rev-parse", "HEAD"]), before);

  let conflict_cleanup = repo
    .command(&[
      "-c",
      "commit.cleanup=strip",
      "commit",
      "--allow-empty",
      "--cleanup=verbatim",
      "-m",
      "feat: ok\n\n# 日本語",
    ])
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(
    !conflict_cleanup.status.success(),
    "P1-3 -c commit.cleanup=strip --cleanup=verbatim -m must fail: {}",
    text(&conflict_cleanup)
  );
  assert!(text(&conflict_cleanup).contains("日本語の文字があります"), "{}", text(&conflict_cleanup));
  assert_eq!(repo.git(&["rev-parse", "HEAD"]), before);
}

#[test]
fn hook_ignores_comments_the_verbose_diff_and_merges() {
  let _hook = HOOK.lock().unwrap_or_else(PoisonError::into_inner);
  let repo = Repo::new("editor");
  repo.install_hooks();
  let base = repo.git(&["rev-parse", "HEAD"]);

  let editor_plain =
    "sh -c 'printf \"feat: editor default\\n\\n# English comment\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let plain = repo
    .command(&["commit", "--allow-empty"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_plain)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(plain.status.success(), "{}", text(&plain));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: editor default");

  fs::write(repo.dir.join("a.txt"), "日本語の差分\n").expect("write a.txt");
  repo.git(&["add", "a.txt"]);
  let editor = "sh -c 'printf \"feat: add a file\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let output = repo
    .command(&["commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(output.status.success(), "{}", text(&output));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: add a file");

  fs::write(repo.dir.join("b.txt"), "日本語の差分2\n").expect("write b.txt");
  repo.git(&["add", "b.txt"]);
  let editor_semi =
    "sh -c 'printf \"feat: semicolon verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let semi = repo
    .command(&["-c", "core.commentChar=;", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_semi)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(semi.status.success(), "{}", text(&semi));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: semicolon verbose");

  fs::write(repo.dir.join("日本語.txt"), "日本語の差分3\n").expect("write 日本語.txt");
  repo.git(&["add", "日本語.txt"]);
  let editor_quoted =
    "sh -c 'printf \"feat: quoted path verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let quoted = repo
    .command(&["-c", "core.quotePath=true", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_quoted)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(quoted.status.success(), "quoted path verbose: {}", text(&quoted));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: quoted path verbose");

  fs::write(repo.dir.join("adv.txt"), "日本語の差分4\n").expect("write adv.txt");
  repo.git(&["add", "adv.txt"]);
  let editor_no_advice = "sh -c 'grep -v -E \"^# (Do not modify|Everything below)\" \"$1\" | { printf \"feat: no scissors advice\\n\"; cat; } > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let no_advice = repo
    .command(&["-c", "advice.scissors=false", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_no_advice)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(no_advice.status.success(), "advice.scissors=false: {}", text(&no_advice));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: no scissors advice");

  fs::write(repo.dir.join("multi.txt"), "日本語の差分5\n").expect("write multi.txt");
  repo.git(&["add", "multi.txt"]);
  let editor_multi =
    "sh -c 'printf \"feat: multi-char comment verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let multi = repo
    .command(&["-c", "core.commentChar=//", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_multi)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(multi.status.success(), "core.commentChar=//: {}", text(&multi));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: multi-char comment verbose");

  let auto_seed = repo.hooked(&["-m", "feat: auto comment verbose\n\n# heading"]);
  assert!(auto_seed.status.success(), "auto seed: {}", text(&auto_seed));
  fs::write(repo.dir.join("auto.txt"), "日本語の差分6\n").expect("write auto.txt");
  repo.git(&["add", "auto.txt"]);
  let auto_comment = repo
    .command(&["-c", "core.commentChar=auto", "commit", "-v", "--amend"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", "true")
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(auto_comment.status.success(), "core.commentChar=auto: {}", text(&auto_comment));

  repo.git(&["config", "core.commentChar", "auto"]);
  let auto_msg = repo.dir.join("auto-scissors.msg");
  fs::write(
    &auto_msg,
    "feat: auto semicolon scissors\n\n# heading\n; ------------------------ >8 ------------------------\n; Do not modify or remove the line above.\ndiff --git a/auto.txt b/auto.txt\nindex 0000000..1111111 100644\n+日本語の差分\n",
  )
  .expect("write auto-scissors.msg");
  let auto_direct = isolated(env!("CARGO_BIN_EXE_xtask"), &repo.dir)
    .args(["commit-msg", auto_msg.to_str().expect("UTF-8 path")])
    .output()
    .expect("xtask commit-msg runs");
  assert!(auto_direct.status.success(), "core.commentChar=auto with semicolon scissors: {}", text(&auto_direct));
  repo.git(&["config", "--unset", "core.commentChar"]);

  fs::write(repo.dir.join("vv.txt"), "日本語の差分7\n").expect("write vv.txt");
  repo.git(&["add", "vv.txt"]);
  let editor_vv = "sh -c 'printf \"feat: double verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let vv = repo
    .command(&["commit", "-vv"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_vv)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(vv.status.success(), "git commit -vv: {}", text(&vv));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: double verbose");

  fs::write(repo.dir.join("mnemonic.txt"), "日本語の差分8\n").expect("write mnemonic.txt");
  repo.git(&["add", "mnemonic.txt"]);
  let editor_mnemonic =
    "sh -c 'printf \"feat: mnemonic prefix verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let mnemonic = repo
    .command(&["-c", "diff.mnemonicPrefix=true", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_mnemonic)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(mnemonic.status.success(), "diff.mnemonicPrefix=true: {}", text(&mnemonic));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: mnemonic prefix verbose");

  fs::write(repo.dir.join("noprefix.txt"), "日本語の差分9\n").expect("write noprefix.txt");
  repo.git(&["add", "noprefix.txt"]);
  let editor_noprefix =
    "sh -c 'printf \"feat: noprefix verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let noprefix = repo
    .command(&["-c", "diff.noprefix=true", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_noprefix)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(noprefix.status.success(), "diff.noprefix=true: {}", text(&noprefix));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: noprefix verbose");

  fs::write(repo.dir.join("日本語2.txt"), "日本語の差分10\n").expect("write 日本語2.txt");
  repo.git(&["add", "日本語2.txt"]);
  let editor_noprefix_q =
    "sh -c 'printf \"feat: noprefix quoted verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let noprefix_q = repo
    .command(&["-c", "diff.noprefix=true", "-c", "core.quotePath=true", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_noprefix_q)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(noprefix_q.status.success(), "diff.noprefix=true quoted: {}", text(&noprefix_q));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: noprefix quoted verbose");

  fs::write(repo.dir.join("a b.txt"), "日本語の差分11\n").expect("write a b.txt");
  repo.git(&["add", "a b.txt"]);
  let editor_space =
    "sh -c 'printf \"feat: unquoted space path verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let space = repo
    .command(&["commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_space)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(space.status.success(), "unquoted space path -v: {}", text(&space));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: unquoted space path verbose");

  fs::write(repo.dir.join("c d.txt"), "日本語の差分12\n").expect("write c d.txt");
  repo.git(&["add", "c d.txt"]);
  let editor_space_np =
    "sh -c 'printf \"feat: unquoted space noprefix verbose\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let space_np = repo
    .command(&["-c", "diff.noprefix=true", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_space_np)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(space_np.status.success(), "unquoted space path noprefix -v: {}", text(&space_np));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: unquoted space noprefix verbose");

  fs::write(repo.dir.join("order1.txt"), "日本語の差分13\n").expect("write order1.txt");
  repo.git(&["add", "order1.txt"]);
  let editor_order1 =
    "sh -c 'printf \"feat: commentString then commentChar\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let order1 = repo
    .command(&["-c", "core.commentString=//", "-c", "core.commentChar=;", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_order1)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(order1.status.success(), "commentString then commentChar: {}", text(&order1));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: commentString then commentChar");

  fs::write(repo.dir.join("order2.txt"), "日本語の差分14\n").expect("write order2.txt");
  repo.git(&["add", "order2.txt"]);
  let editor_order2 =
    "sh -c 'printf \"feat: commentChar then commentString\\n\" | cat - \"$1\" > \"$1.new\" && mv \"$1.new\" \"$1\"' -";
  let order2 = repo
    .command(&["-c", "core.commentChar=;", "-c", "core.commentString=//", "commit", "-v"])
    .env("LC_ALL", "C")
    .env("GIT_EDITOR", editor_order2)
    .env("FRAKTORY_TOOLS_WORKSPACE", root())
    .output()
    .expect("git commit runs");
  assert!(order2.status.success(), "commentChar then commentString: {}", text(&order2));
  assert_eq!(repo.git(&["log", "-1", "--format=%B"]), "feat: commentChar then commentString");

  let checked = repo.check(&base, "HEAD");
  assert!(checked.status.success(), "{}", text(&checked));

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
