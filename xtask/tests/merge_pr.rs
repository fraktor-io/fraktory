//! Integration tests of `xtask merge-pr` (and its `scripts/takt/merge-pr.sh` entrypoint) with `gh` replaced by the
//! Rust `merge-pr-gh-stub` example binary on `PATH`.
//!
//! Every test runs in its own temporary git repository and stub directory (`GH_STUB_DIR`), driven by a deterministic
//! `StubState` table serialized to `state.json`.

#[path = "../examples/merge_pr_gh_stub/state.rs"]
mod stub_state;

#[path = "support/xtask.rs"]
mod xtask;

use std::{
  collections::BTreeMap,
  env,
  ffi::OsStr,
  fs,
  os::unix::fs::symlink,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::{
    atomic::{AtomicUsize, Ordering},
    OnceLock,
  },
  time::{SystemTime, UNIX_EPOCH},
};

use stub_state::{
  load_state, save_state, CheckRecord, CheckRunRecord, CommentRecord, PullRequestRecord, StubState, CALLS_FILE,
};

const OTHER_HEAD: &str = "1111111111111111111111111111111111111111";
const PR24_HEAD: &str = "2424242424242424242424242424242424242424";

const CODEX: &str = "chatgpt-codex-connector[bot]";
const VIEWER: &str = "merger";
const WAITED: u64 = 900;
// 待ち時間が足りない側の試験は、xtask が動くまでの数十秒で境界を越えないように、余裕を持たせる。
const NOT_WAITED: u64 = 600;

static NEXT_ID: AtomicUsize = AtomicUsize::new(0);
static GH_STUB_BIN: OnceLock<PathBuf> = OnceLock::new();

/// A change that a case makes to the state of the stub before the run.
type ChangeState = fn(&mut StubState);

fn gh_stub_bin() -> &'static Path {
  GH_STUB_BIN.get_or_init(|| {
    let xtask_bin = Path::new(env!("CARGO_BIN_EXE_xtask"));
    let profile_dir = xtask_bin.parent().expect("xtask bin parent dir");
    let parent = profile_dir.parent().expect("cargo target dir");
    let target_dir = match env::var_os("CARGO_BUILD_TARGET") {
      | Some(triple) if !triple.is_empty() && parent.file_name() == Some(triple.as_os_str()) => {
        parent.parent().expect("cargo target root")
      },
      | _ => parent,
    };
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root");
    let mut cmd = Command::new(env!("CARGO"));
    cmd.current_dir(repo_root).env("CARGO_TARGET_DIR", target_dir).args([
      "build",
      "--quiet",
      "--locked",
      "-p",
      "xtask",
      "--example",
      "merge-pr-gh-stub",
      "--message-format=json",
    ]);
    if profile_dir.file_name() == Some(OsStr::new("release")) {
      cmd.arg("--release");
    }
    let output = cmd.output().expect("build merge-pr-gh-stub example");
    assert!(
      output.status.success(),
      "failed to build merge-pr-gh-stub example: {}",
      String::from_utf8_lossy(&output.stderr)
    );
    let stub_bin = String::from_utf8_lossy(&output.stdout)
      .lines()
      .filter_map(|line| serde_json::from_str::<serde_json::Value>(line).ok())
      .filter(|msg| msg.get("reason").and_then(|v| v.as_str()) == Some("compiler-artifact"))
      .filter(|msg| msg.get("target").and_then(|t| t.get("name")).and_then(|v| v.as_str()) == Some("merge-pr-gh-stub"))
      .filter_map(|msg| msg.get("executable").and_then(|v| v.as_str()).map(PathBuf::from))
      .next_back()
      .expect("cargo build JSON did not report merge-pr-gh-stub executable");
    assert!(stub_bin.exists(), "expected stub binary at {}", stub_bin.display());
    stub_bin
  })
}

/// An isolated temporary git repository and Rust `gh` stub directory.
struct Fixture {
  base: PathBuf,
  bin_dir: PathBuf,
  repo_dir: PathBuf,
  stub_dir: PathBuf,
  feature_head: String,
}

impl Fixture {
  fn new(name: &str) -> Self {
    let seq = NEXT_ID.fetch_add(1, Ordering::Relaxed);
    let base = env::temp_dir().join(format!("xtask-merge-pr-{}-{seq}-{name}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    let bin_dir = base.join("bin");
    let repo_dir = base.join("repo");
    let stub_dir = base.join("stub");
    fs::create_dir_all(&bin_dir).expect("create bin dir");
    fs::create_dir_all(&stub_dir).expect("create stub dir");
    symlink(gh_stub_bin(), bin_dir.join("gh")).expect("symlink gh stub");
    fs::write(stub_dir.join(CALLS_FILE), "").expect("create calls log");

    git_ok(&base, &["-c", "init.defaultBranch=main", "init", repo_dir.to_str().unwrap()]);
    git_ok(&repo_dir, &["remote", "add", "origin", "https://github.com/fraktor-io/fraktory.git"]);
    git_ok(
      &repo_dir,
      &[
        "-c",
        "commit.gpgsign=false",
        "-c",
        "user.email=test@example.com",
        "-c",
        "user.name=test",
        "commit",
        "--allow-empty",
        "-m",
        "main",
      ],
    );
    git_ok(&repo_dir, &["switch", "-c", "feature"]);
    git_ok(
      &repo_dir,
      &[
        "-c",
        "commit.gpgsign=false",
        "-c",
        "user.email=test@example.com",
        "-c",
        "user.name=test",
        "commit",
        "--allow-empty",
        "-m",
        "feature",
      ],
    );
    let feature_head = git_stdout(&repo_dir, &["rev-parse", "HEAD"]);

    let mut branches = BTreeMap::new();
    branches.insert("feature".to_owned(), 30);

    let mut pull_requests = BTreeMap::new();
    pull_requests.insert(30, open_pr(30, &feature_head));
    pull_requests.insert(24, open_pr(24, PR24_HEAD));

    let state = StubState {
      branches,
      pull_requests,
      checks: default_checks("pass"),
      comments: Some(BTreeMap::from([
        (30, vec![codex_comment(&feature_head, "completed")]),
        (24, vec![codex_comment(PR24_HEAD, "completed")]),
      ])),
      check_runs: Some(vec![ci_run(60), code_rabbit_run("completed", Some("success"), Some("Finished"), 60)]),
      ready_at: Some(seconds_ago(60)),
      viewer: Some(VIEWER.to_owned()),
      comment_rejected: false,
      total_threads: Some(3),
      unresolved_threads: 0,
      merge_queue: false,
      merge_queue_hidden: false,
      auto_rejected: false,
      enqueue_reject: None,
      expected_repository: Some("fraktor-io/fraktory".to_owned()),
    };
    save_state(&stub_dir, &state).expect("write initial state");

    Self { base, bin_dir, repo_dir, stub_dir, feature_head }
  }

  fn switch_branch(&self, branch: &str) {
    git_ok(&self.repo_dir, &["switch", branch]);
  }

  fn remove_origin(&self) {
    git_ok(&self.repo_dir, &["remote", "remove", "origin"]);
  }

  fn set_origin(&self, url: &str) {
    git_ok(&self.repo_dir, &["remote", "set-url", "origin", url]);
  }

  fn mutate_state(&self, f: impl FnOnce(&mut StubState)) {
    let mut state = load_state(&self.stub_dir).expect("load state");
    f(&mut state);
    save_state(&self.stub_dir, &state).expect("save state");
  }

  fn set_checks(&self, gate: &str) {
    self.mutate_state(|state| {
      state.checks = default_checks(gate);
    });
  }

  /// Every wait for CodeRabbit took `secs`, and its latest check run is `code_rabbit`.
  fn wait_for_code_rabbit(&self, secs: u64, code_rabbit: Option<CheckRunRecord>) {
    self.mutate_state(|state| {
      state.ready_at = Some(seconds_ago(secs));
      state.check_runs = Some([Some(ci_run(secs)), code_rabbit].into_iter().flatten().collect());
    });
  }

  fn set_comments(&self, comments: Option<Vec<CommentRecord>>) {
    self.mutate_state(|state| state.comments = comments.map(|comments| BTreeMap::from([(30, comments)])));
  }

  /// The comments that the run posted.
  fn posted(&self) -> Vec<String> {
    let comments = load_state(&self.stub_dir).expect("load state").comments.unwrap_or_default();
    let posted = comments.get(&30).into_iter().flatten().filter(|comment| comment.login == VIEWER);
    posted.map(|comment| comment.body.clone()).collect()
  }

  /// Every call that wrote to GitHub.
  fn writes(&self) -> Vec<String> {
    let written = |call: &String| ["pr merge ", "enqueue ", "comment "].iter().any(|write| call.starts_with(write));
    self.calls().into_iter().filter(written).collect()
  }

  fn run(&self, args: &[&str]) -> Output {
    self.run_with_gh_repo(None, args)
  }

  fn run_with_gh_repo(&self, gh_repo: Option<&str>, args: &[&str]) -> Output {
    let path = format!("{}:{}", self.bin_dir.display(), env::var("PATH").unwrap_or_default());
    xtask::direct(|command| {
      match gh_repo {
        | Some(value) => command.env("GH_REPO", value),
        | None => command.env_remove("GH_REPO"),
      };
      command
        .current_dir(&self.repo_dir)
        .arg("merge-pr")
        .args(args)
        .env("PATH", path)
        .env("GH_STUB_DIR", &self.stub_dir)
        .output()
        .expect("run xtask merge-pr")
    })
  }

  fn run_shell_entrypoint(&self, args: &[&str]) -> Output {
    let path = format!("{}:{}", self.bin_dir.display(), env::var("PATH").unwrap_or_default());
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root");
    let script = repo_root.join("scripts/takt/merge-pr.sh");
    xtask::script(&script, |command| {
      command
        .current_dir(&self.repo_dir)
        .args(args)
        .env("PATH", path)
        .env("GH_STUB_DIR", &self.stub_dir)
        .env_remove("GH_REPO")
        .output()
        .expect("run scripts/takt/merge-pr.sh")
    })
  }

  fn calls(&self) -> Vec<String> {
    fs::read_to_string(self.stub_dir.join(CALLS_FILE)).expect("read calls").lines().map(str::to_owned).collect()
  }

  fn merge_and_enqueue_calls(&self) -> Vec<String> {
    self.calls().into_iter().filter(|call| call.starts_with("pr merge ") || call.starts_with("enqueue ")).collect()
  }
}

impl Drop for Fixture {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.base);
  }
}

fn open_pr(number: u64, head: &str) -> PullRequestRecord {
  PullRequestRecord {
    number,
    head_ref_oid: head.to_owned(),
    graphql_head_ref_oid: None,
    state: "OPEN".to_owned(),
    merge_state_status: "CLEAN".to_owned(),
    is_in_merge_queue: false,
    auto_merge_enabled: false,
  }
}

fn seconds_ago(secs: u64) -> u64 {
  SystemTime::now().duration_since(UNIX_EPOCH).expect("clock").as_secs() - secs
}

fn comment(login: &str, body: &str) -> CommentRecord {
  CommentRecord { login: login.to_owned(), body: body.to_owned() }
}

/// The summary comment of Codex, in the shape that it posts on real pull requests.
fn codex_comment(commit: &str, status: &str) -> CommentRecord {
  let state = format!(
    r#"{{"code_review":{{"commit_sha":"{commit}","has_any_findings":false,"has_unresolved_findings":false,"status":"{status}"}},"security_review":{{"commit_sha":null,"has_any_findings":null,"has_unresolved_findings":null,"status":null}}}}"#
  );
  comment(
    CODEX,
    &format!("<!-- codex-pull-request-review-summary -->\n<!-- codex-review-state:v1 {state} -->\n\n<details>"),
  )
}

fn check_run(app: &str, status: &str, conclusion: Option<&str>, title: Option<&str>, secs: u64) -> CheckRunRecord {
  CheckRunRecord {
    id: 1,
    app: app.to_owned(),
    status: status.to_owned(),
    conclusion: conclusion.map(str::to_owned),
    title: title.map(str::to_owned),
    started: Some(seconds_ago(secs)),
  }
}

fn ci_run(secs: u64) -> CheckRunRecord {
  check_run("github-actions", "completed", Some("success"), None, secs)
}

fn code_rabbit_run(status: &str, conclusion: Option<&str>, title: Option<&str>, secs: u64) -> CheckRunRecord {
  check_run("coderabbitai", status, conclusion, title, secs)
}

fn rate_limited(secs: u64) -> CheckRunRecord {
  code_rabbit_run("completed", Some("neutral"), Some("Review rate limited"), secs)
}

fn default_checks(gate: &str) -> Vec<CheckRecord> {
  [
    ("Fraktory CI Gate", gate),
    (
      "(github.event.action != 'edited' || github.event.changes.base) && 'Fraktory CI Gate' || 'Fraktory CI skipped for text edit'",
      "skipping",
    ),
    ("Run CI", "skipping"),
    ("Run CI / Rust and Quint", "pass"),
    ("CodeRabbit", "pass"),
  ]
  .into_iter()
  .map(|(name, bucket)| CheckRecord { name: name.to_owned(), bucket: bucket.to_owned() })
  .collect()
}

fn plain_merge_calls(number: u64, head: &str) -> Vec<String> {
  vec![
    format!("pr merge {number} --auto --rebase --match-head-commit {head}"),
    format!("pr merge {number} --rebase --match-head-commit {head}"),
  ]
}

fn git_ok(dir: &Path, args: &[&str]) {
  let output = Command::new("git").current_dir(dir).args(args).output().expect("run git");
  assert!(output.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&output.stderr));
}

fn git_stdout(dir: &Path, args: &[&str]) -> String {
  let output = Command::new("git").current_dir(dir).args(args).output().expect("run git");
  assert!(output.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&output.stderr));
  String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn assert_outcome(output: &Output, expected: &str) {
  assert!(
    output.status.success(),
    "expected exit 0, got {:?}, stderr: {}",
    output.status.code(),
    String::from_utf8_lossy(&output.stderr)
  );
  assert_eq!(String::from_utf8_lossy(&output.stdout), expected, "stderr: {}", String::from_utf8_lossy(&output.stderr));
}

#[test]
fn no_arg_merges_current_branch_pr_at_local_head() {
  let fx = Fixture::new("no-arg");
  let output = fx.run(&[]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(30, &fx.feature_head));
  assert!(!fx.calls().iter().any(|call| call.starts_with("workflow ")));
}

#[test]
fn no_arg_dry_run_checks_without_merging() {
  let fx = Fixture::new("no-arg-dry");
  let output = fx.run(&["--dry-run"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn no_arg_fails_when_pr_head_differs_from_local_head() {
  let fx = Fixture::new("no-arg-head");
  fx.mutate_state(|state| {
    state.pull_requests.get_mut(&30).unwrap().head_ref_oid = OTHER_HEAD.to_owned();
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn no_arg_fails_when_current_branch_has_no_pr() {
  let fx = Fixture::new("no-arg-no-pr");
  fx.switch_branch("main");
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn merges_pinned_to_the_head_of_the_pull_request_from_another_branch() {
  let fx = Fixture::new("number-other-branch");
  fx.switch_branch("main");
  let output = fx.run(&["24"]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(24, PR24_HEAD));
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(stderr.contains(&format!("merge: PR #24 を HEAD {PR24_HEAD} に固定してマージした")), "{stderr}");
}

#[test]
fn dry_run_with_number_does_not_merge() {
  let fx = Fixture::new("number-dry");
  fx.switch_branch("main");
  let output = fx.run(&["--dry-run", "24"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn number_merges_specified_pr_even_when_branch_has_another_pr() {
  let fx = Fixture::new("number-on-other-pr");
  let output = fx.run(&["24"]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(24, PR24_HEAD));
}

#[test]
fn an_unreadable_pull_request_fails() {
  let fx = Fixture::new("number-missing");
  fx.switch_branch("main");
  let output = fx.run(&["99"]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
  assert!(String::from_utf8_lossy(&output.stderr).contains("merge: PR #99 を読めない"));
}

#[test]
fn only_ci_gate_is_required() {
  let fx = Fixture::new("comments-absent");
  fx.mutate_state(|state| state.checks.retain(|check| check.name == "Fraktory CI Gate"));
  let output = fx.run(&[]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(30, &fx.feature_head));
}

#[test]
fn ci_gate_pending_retries() {
  let fx = Fixture::new("gate-pending");
  fx.set_checks("pending");
  let output = fx.run(&[]);
  assert_outcome(&output, "RETRY");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn ci_gate_failure_fails() {
  let fx = Fixture::new("gate-failure");
  fx.set_checks("fail");
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn unreadable_review_threads_exit_without_an_outcome() {
  let fx = Fixture::new("threads-unreadable");
  fx.mutate_state(|state| state.total_threads = None);
  let output = fx.run(&[]);
  assert_eq!(output.status.code(), Some(1));
  assert!(output.stdout.is_empty());
  assert!(String::from_utf8_lossy(&output.stderr).contains("レビュースレッドを読めない"));
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn more_than_one_page_of_review_threads_fails_even_when_none_are_unresolved() {
  let fx = Fixture::new("threads-over-limit");
  fx.mutate_state(|state| state.total_threads = Some(101));
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(String::from_utf8_lossy(&output.stderr).contains("レビュースレッドが 101 件"));
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn unresolved_review_threads_fails() {
  let fx = Fixture::new("threads");
  fx.mutate_state(|state| {
    state.unresolved_threads = 2;
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn codex_not_finished_for_the_head_retries_even_after_the_code_rabbit_wait() {
  let head = |fx: &Fixture| fx.feature_head.clone();
  let broken = |_: &Fixture| comment(CODEX, "<!-- codex-review-state:v1 {\"code_review\": -->");
  let without_commit =
    |_: &Fixture| comment(CODEX, r#"<!-- codex-review-state:v1 {"code_review":{"status":"completed"}} -->"#);
  let spoofed = |fx: &Fixture| comment("chatgpt-codex-connector", &codex_comment(&fx.feature_head, "completed").body);
  type Comments<'a> = &'a dyn Fn(&Fixture) -> Option<Vec<CommentRecord>>;
  let cases: [(&str, Comments, &str); 8] = [
    ("absent", &|_| Some(vec![]), "状態のコメントがまだ無い"),
    ("other-comment", &|_| Some(vec![comment(CODEX, "Codex")]), "状態のコメントがまだ無い"),
    ("spoofed", &|fx| Some(vec![spoofed(fx)]), "状態のコメントがまだ無い"),
    ("unfinished", &|fx| Some(vec![codex_comment(&head(fx), "in_progress")]), "まだ終わっていない"),
    ("old-head", &|_| Some(vec![codex_comment(OTHER_HEAD, "completed")]), "今の HEAD"),
    ("broken", &|fx| Some(vec![broken(fx)]), "状態を読めない"),
    ("without-commit", &|fx| Some(vec![without_commit(fx)]), "状態を読めない"),
    ("unreadable", &|_| None, "状態を読めない"),
  ];
  for (name, comments, reason) in cases {
    for secs in [NOT_WAITED, WAITED] {
      let fx = Fixture::new(name);
      fx.wait_for_code_rabbit(secs, Some(rate_limited(secs)));
      fx.set_comments(comments(&fx));
      let output = fx.run(&[]);
      assert_outcome(&output, "RETRY");
      assert!(fx.writes().is_empty(), "{name}: {:?}", fx.writes());
      let stderr = String::from_utf8_lossy(&output.stderr);
      assert!(stderr.lines().last().unwrap().contains(reason), "{name}: {stderr}");
    }
  }
}

/// The check runs of CodeRabbit that did not review anything, and how the comment words them.
fn unfinished_code_rabbit(secs: u64) -> Vec<(Option<CheckRunRecord>, &'static str)> {
  let run = |status, conclusion, title| Some(code_rabbit_run(status, conclusion, title, secs));
  vec![
    (Some(rate_limited(secs)), "conclusion は `neutral`、見出しは「Review rate limited」"),
    (
      run("completed", Some("skipped"), Some("No files to review")),
      "conclusion は `skipped`、見出しは「No files to review」",
    ),
    (run("completed", Some("skipped"), Some("Review paused")), "conclusion は `skipped`、見出しは「Review paused」"),
    (run("completed", Some("failure"), None), "conclusion は `failure`、見出しは無い"),
    (run("in_progress", None, None), "conclusion はまだ無く、status は `in_progress`、見出しは無い"),
    (None, "チェックなし"),
    // 名前をまねた別のアプリのチェックは数えない。
    (Some(check_run("github-actions", "completed", Some("success"), Some("Finished"), secs)), "チェックなし"),
  ]
}

#[test]
fn an_unfinished_code_rabbit_retries_before_the_wait_is_over() {
  for (code_rabbit, state) in unfinished_code_rabbit(NOT_WAITED) {
    let fx = Fixture::new("rabbit-wait");
    fx.wait_for_code_rabbit(NOT_WAITED, code_rabbit);
    let output = fx.run(&[]);
    assert_outcome(&output, "RETRY");
    assert!(fx.writes().is_empty(), "{state}: {:?}", fx.writes());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains(state), "{state}: {stderr}");
    assert!(stderr.contains("CodeRabbit のレビューがまだ終わっておらず"), "{state}: {stderr}");
  }
}

#[test]
fn an_unfinished_code_rabbit_is_recorded_and_skipped_after_the_wait() {
  for (code_rabbit, state) in unfinished_code_rabbit(WAITED) {
    let fx = Fixture::new("rabbit-skip");
    fx.wait_for_code_rabbit(WAITED, code_rabbit);
    let output = fx.run(&[]);
    assert_outcome(&output, "SUCCESS");
    let mut expected = vec!["comment 30".to_owned()];
    expected.extend(plain_merge_calls(30, &fx.feature_head));
    assert_eq!(fx.writes(), expected);
    let posted = fx.posted();
    assert_eq!(posted.len(), 1, "{posted:?}");
    for part in [state, &format!("HEAD `{}`", fx.feature_head), "15 分（900 秒）"] {
      assert!(posted[0].contains(part), "{part}: {}", posted[0]);
    }
    assert!(!posted[0].contains('@'), "{}", posted[0]);
  }
}

#[test]
fn each_wait_for_code_rabbit_holds_the_merge_back() {
  let cases: [(&str, ChangeState); 7] = [
    ("ready", |state| state.ready_at = Some(seconds_ago(NOT_WAITED))),
    ("draft", |state| state.ready_at = None),
    ("first-ci", |state| state.check_runs = Some(vec![ci_run(NOT_WAITED), rate_limited(WAITED)])),
    ("no-ci", |state| state.check_runs = Some(vec![rate_limited(WAITED)])),
    ("check-run", |state| state.check_runs = Some(vec![ci_run(WAITED), rate_limited(NOT_WAITED)])),
    ("check-run-queued", |state| {
      let queued = CheckRunRecord { started: None, ..code_rabbit_run("queued", None, None, 0) };
      state.check_runs = Some(vec![ci_run(WAITED), queued]);
    }),
    ("unreadable", |state| state.check_runs = None),
  ];
  for (name, shorten) in cases {
    let fx = Fixture::new(name);
    fx.wait_for_code_rabbit(WAITED, Some(rate_limited(WAITED)));
    fx.mutate_state(shorten);
    let output = fx.run(&[]);
    assert_outcome(&output, "RETRY");
    assert!(fx.writes().is_empty(), "{name}: {:?}", fx.writes());
  }
}

#[test]
fn the_first_ci_run_and_the_latest_code_rabbit_run_start_the_waits() {
  let fx = Fixture::new("runs-order");
  let finished = |secs| code_rabbit_run("completed", Some("success"), Some("Finished"), secs);
  fx.wait_for_code_rabbit(WAITED, None);
  let set_runs = |runs| fx.mutate_state(|state| state.check_runs = Some(runs));

  set_runs(vec![ci_run(WAITED), finished(WAITED), rate_limited(NOT_WAITED)]);
  assert_outcome(&fx.run(&["--dry-run"]), "RETRY");
  set_runs(vec![ci_run(WAITED), rate_limited(NOT_WAITED), finished(60)]);
  assert_outcome(&fx.run(&["--dry-run"]), "SUCCESS");
  set_runs(vec![ci_run(60), ci_run(WAITED), rate_limited(WAITED)]);
  assert_outcome(&fx.run(&["--dry-run"]), "SUCCESS");
  assert!(fx.writes().is_empty());
}

#[test]
fn an_unresolved_thread_fails_before_the_skip_is_recorded() {
  let fx = Fixture::new("rabbit-unresolved");
  fx.wait_for_code_rabbit(WAITED, Some(rate_limited(WAITED)));
  fx.mutate_state(|state| state.unresolved_threads = 1);
  assert_outcome(&fx.run(&[]), "FAIL");
  assert!(fx.writes().is_empty(), "{:?}", fx.writes());
}

#[test]
fn a_dry_run_that_would_skip_code_rabbit_writes_nothing() {
  let fx = Fixture::new("rabbit-dry");
  let skips = "CodeRabbit のレビューを飛ばすことをコメントに残す";
  let reviewed = fx.run(&["--dry-run"]);
  assert_outcome(&reviewed, "SUCCESS");
  assert!(!String::from_utf8_lossy(&reviewed.stderr).contains(skips));
  fx.wait_for_code_rabbit(WAITED, Some(rate_limited(WAITED)));
  let skipped = fx.run(&["--dry-run"]);
  assert_outcome(&skipped, "SUCCESS");
  assert!(String::from_utf8_lossy(&skipped.stderr).contains(skips));
  assert!(fx.writes().is_empty(), "{:?}", fx.writes());
}

#[test]
fn a_skip_is_recorded_once_for_each_head() {
  let fx = Fixture::new("rabbit-once");
  fx.wait_for_code_rabbit(WAITED, Some(rate_limited(WAITED)));
  fx.mutate_state(|state| state.merge_queue = true);
  assert_outcome(&fx.run(&[]), "PARTIAL_SUCCESS");
  assert_eq!(fx.writes(), ["comment 30".to_owned(), format!("enqueue PR_30 {}", fx.feature_head)]);
  assert_outcome(&fx.run(&[]), "PARTIAL_SUCCESS");
  let posted = fx.posted();
  assert_eq!(posted.len(), 1, "{posted:?}");

  // 別の HEAD についてのコメントと、別の投稿者が目印をまねたコメントは、残したことに数えない。
  let codex = codex_comment(&fx.feature_head, "completed");
  for other in [comment(VIEWER, &posted[0].replace(&fx.feature_head, OTHER_HEAD)), comment("someone", &posted[0])] {
    fx.set_comments(Some(vec![codex.clone(), other]));
    assert_outcome(&fx.run(&[]), "PARTIAL_SUCCESS");
    assert_eq!(fx.posted().last(), posted.last());
  }
}

#[test]
fn a_skip_that_cannot_be_recorded_fails_without_merging() {
  let cases: [(&str, ChangeState, &str); 2] = [
    ("rabbit-post", |state| state.comment_rejected = true, "Resource not accessible by integration"),
    ("rabbit-viewer", |state| state.viewer = None, "自分のログインを読めない"),
  ];
  for (name, break_comment, reason) in cases {
    for merge_queue in [false, true] {
      let fx = Fixture::new(name);
      fx.wait_for_code_rabbit(WAITED, Some(rate_limited(WAITED)));
      fx.mutate_state(|state| {
        state.merge_queue = merge_queue;
        break_comment(state);
      });
      let output = fx.run(&[]);
      assert_outcome(&output, "FAIL");
      assert!(fx.writes().is_empty(), "{name}: {:?}", fx.writes());
      let stderr = String::from_utf8_lossy(&output.stderr);
      assert!(stderr.contains(reason), "{name}: {stderr}");
    }
  }
}

#[test]
fn finished_reviews_merge_without_a_comment() {
  let fx = Fixture::new("reviewed");
  assert_outcome(&fx.run(&[]), "SUCCESS");
  assert_eq!(fx.writes(), plain_merge_calls(30, &fx.feature_head));
}

#[test]
fn merge_queue_enqueues_clean_pr_pinned_to_head() {
  let fx = Fixture::new("queue-clean");
  fx.mutate_state(|state| {
    state.merge_queue = true;
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "PARTIAL_SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), [format!("enqueue PR_30 {}", fx.feature_head)]);
}

#[test]
fn merge_queue_enqueues_even_when_auto_merge_is_rejected() {
  let fx = Fixture::new("queue-auto-rejected");
  fx.mutate_state(|state| {
    state.merge_queue = true;
    state.auto_rejected = true;
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "PARTIAL_SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), [format!("enqueue PR_30 {}", fx.feature_head)]);
}

#[test]
fn enqueues_pinned_to_the_head_on_a_base_with_a_merge_queue() {
  let fx = Fixture::new("queue-number");
  fx.switch_branch("main");
  fx.mutate_state(|state| {
    state.merge_queue = true;
  });
  let output = fx.run(&["24"]);
  assert_outcome(&output, "PARTIAL_SUCCESS");
  let calls = fx.calls();
  assert!(!calls.iter().any(|call| call.starts_with("pr merge ")), "{calls:?}");
  let enqueues: Vec<&String> = calls.iter().filter(|call| call.contains("pullRequestId=")).collect();
  assert_eq!(enqueues.len(), 1, "{calls:?}");
  assert!(enqueues[0].contains(&format!("-f pullRequestId=PR_24 -f expectedHeadOid={PR24_HEAD} ")), "{}", enqueues[0]);
  assert_eq!(fx.merge_and_enqueue_calls(), [format!("enqueue PR_24 {PR24_HEAD}")]);
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(stderr.contains(&format!("merge: PR #24 をマージキューに入れた（HEAD {PR24_HEAD}）")), "{stderr}");
}

#[test]
fn merge_queue_enqueue_rejection_fails_with_github_reason() {
  let fx = Fixture::new("queue-rejected");
  fx.mutate_state(|state| {
    state.merge_queue = true;
    state.enqueue_reject = Some(r#"Pull request Required status check "Fraktory CI Gate" is expected."#.to_owned());
    state.pull_requests.get_mut(&30).unwrap().merge_state_status = "BLOCKED".to_owned();
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "FAIL");
  assert!(fx.merge_and_enqueue_calls().is_empty());
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(stderr.contains(r#"Fraktory CI Gate" is expected"#), "{stderr}");
}

#[test]
fn merge_queue_already_queued_returns_partial_success_without_reenqueue() {
  let fx = Fixture::new("queue-already");
  fx.mutate_state(|state| {
    state.merge_queue = true;
    state.pull_requests.get_mut(&30).unwrap().is_in_merge_queue = true;
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "PARTIAL_SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn merge_queue_dry_run_does_not_enqueue() {
  let fx = Fixture::new("queue-dry");
  fx.mutate_state(|state| {
    state.merge_queue = true;
  });
  let output = fx.run(&["--dry-run"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn merge_queue_hidden_falls_back_to_plain_merge_and_returns_partial_success() {
  let fx = Fixture::new("queue-hidden");
  fx.mutate_state(|state| {
    state.merge_queue = true;
    state.merge_queue_hidden = true;
    state.auto_rejected = true;
  });
  let output = fx.run(&[]);
  assert_outcome(&output, "PARTIAL_SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(30, &fx.feature_head));
}

#[test]
fn a_queue_entry_at_another_head_is_not_reported_as_queued() {
  let fx = Fixture::new("queue-moved");
  fx.mutate_state(|state| {
    state.merge_queue = true;
    let pr = state.pull_requests.get_mut(&24).unwrap();
    pr.is_in_merge_queue = true;
    pr.graphql_head_ref_oid = Some(OTHER_HEAD.to_owned());
  });
  let output = fx.run(&["24"]);
  assert_outcome(&output, "FAIL");
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(stderr.contains("merge: PR #24 をマージキューに入れられない: GraphQL: Head branch was modified"), "{stderr}");
}

#[test]
fn gh_repo_owner_repo_works_without_git_remote() {
  let fx = Fixture::new("gh-repo-no-remote");
  fx.remove_origin();
  let output = fx.run_with_gh_repo(Some("fraktor-io/fraktory"), &["--dry-run"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn gh_repo_host_owner_repo_works_without_git_remote() {
  let fx = Fixture::new("gh-repo-host-no-remote");
  fx.remove_origin();
  let output = fx.run_with_gh_repo(Some("work.github.com/fraktor-io/fraktory"), &[]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(30, &fx.feature_head));
}

#[test]
fn gh_repo_overrides_different_git_remote() {
  let fx = Fixture::new("gh-repo-over-remote");
  fx.set_origin("https://github.com/someone/fraktory-fork.git");
  fx.switch_branch("main");
  let output = fx.run_with_gh_repo(Some("fraktor-io/fraktory"), &["24"]);
  assert_outcome(&output, "SUCCESS");
  assert_eq!(fx.merge_and_enqueue_calls(), plain_merge_calls(24, PR24_HEAD));
}

#[test]
fn gh_repo_names_the_repository_of_every_query() {
  let fx = Fixture::new("gh-repo");
  fx.mutate_state(|state| {
    state.expected_repository = Some("someone/elsewhere".to_owned());
  });
  let output = fx.run_with_gh_repo(Some("j5ik2o.github.com/someone/elsewhere"), &["--dry-run", "24"]);
  assert_outcome(&output, "SUCCESS");
  let calls = fx.calls();
  assert!(!calls.iter().any(|call| call.starts_with("repo view")), "{calls:?}");
  let api: Vec<&String> = calls.iter().filter(|call| call.starts_with("api ")).collect();
  assert!(!api.is_empty());
  for call in &api {
    assert!(call.contains("-f owner=someone -f name=elsewhere") || call.contains("repos/someone/elsewhere/"), "{call}");
  }
  let pinned = calls.iter().filter(|call| call.ends_with(" --hostname github.com")).count();
  assert_eq!(pinned, api.len(), "{calls:?}");
}

#[test]
fn gh_repo_without_a_host_leaves_the_host_of_gh_api_to_gh() {
  let fx = Fixture::new("gh-repo-no-host");
  fx.mutate_state(|state| {
    state.expected_repository = Some("someone/elsewhere".to_owned());
  });
  let output = fx.run_with_gh_repo(Some("someone/elsewhere"), &["--dry-run", "24"]);
  assert_outcome(&output, "SUCCESS");
  let calls = fx.calls();
  assert!(calls.iter().any(|call| call.contains("-f owner=someone -f name=elsewhere")), "{calls:?}");
  assert!(!calls.iter().any(|call| call.contains("--hostname")), "{calls:?}");
}

#[test]
fn a_malformed_gh_repo_fails_without_calling_gh() {
  for gh_repo in [
    "https://github.com/fraktor-io/fraktory",
    "fraktor-io",
    "fraktor-io/fraktory/",
    "fraktor-io//fraktory",
    "github.com/fraktor-io/fraktory/x",
    "fraktor-io/frak tory",
    "fraktor-io/..",
    "ghe.example.com/fraktor-io/fraktory",
  ] {
    let fx = Fixture::new("gh-repo-malformed");
    fx.switch_branch("main");
    let output = fx.run_with_gh_repo(Some(gh_repo), &["24"]);
    assert_outcome(&output, "FAIL");
    assert!(fx.calls().is_empty(), "{gh_repo}: {:?}", fx.calls());
    assert!(
      String::from_utf8_lossy(&output.stderr).contains(&format!("merge: GH_REPO（{gh_repo}）")),
      "{gh_repo}: {}",
      String::from_utf8_lossy(&output.stderr)
    );
  }
}

#[test]
fn gh_repo_empty_falls_back_to_git_remote() {
  let fx = Fixture::new("gh-repo-empty");
  let output = fx.run_with_gh_repo(Some(""), &["--dry-run"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn a_bad_argument_is_a_usage_error_without_calling_gh() {
  for args in [&["24x"][..], &[""], &["1", "2"]] {
    let fx = Fixture::new("usage");
    let output = fx.run(args);
    assert_eq!(output.status.code(), Some(2), "{args:?}");
    assert!(output.stdout.is_empty(), "{args:?}");
    assert!(fx.calls().is_empty(), "{args:?}");
  }
}

#[test]
fn a_bad_argument_comes_before_a_malformed_gh_repo() {
  let fx = Fixture::new("usage-gh-repo");
  let output = fx.run_with_gh_repo(Some("fraktor-io"), &["24x"]);
  assert_eq!(output.status.code(), Some(2));
  assert!(output.stdout.is_empty());
}

#[test]
fn shell_entrypoint_forwards_to_xtask_merge_pr() {
  let fx = Fixture::new("shell-entrypoint");
  let output = fx.run_shell_entrypoint(&["--dry-run"]);
  assert_outcome(&output, "SUCCESS");
  assert!(fx.merge_and_enqueue_calls().is_empty());
}

#[test]
fn stub_rejects_unexpected_jq_filter() {
  let fx = Fixture::new("bad-jq");
  let output = Command::new(gh_stub_bin())
    .current_dir(&fx.repo_dir)
    .args(["pr", "view", "24", "--json", "number,headRefOid,state", "--jq", ".number"])
    .env("GH_STUB_DIR", &fx.stub_dir)
    .output()
    .expect("run gh stub");
  assert!(!output.status.success());
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(stderr.contains("pr view の --jq が期待と違う"), "{stderr}");
}
