//! Integration and negative-control tests for `cargo xtask bug-pr-mbt`.
//!
//! Uses a stub `gh` binary in `PATH` and temporary git repositories so every scenario runs deterministically offline:
//! - `merge_group` safe skip for non-bug PRs
//! - `Closes #N`, full URL (same-repo vs other-repo), inline backtick, and fenced code block boundary tests
//! - `--since` cutoff enforcement vs grandfathering vs invalid timestamp Fail Closed
//! - Shift-left evidence pass / fail (day-1 fail on missing heading, stage, or check/reason)
//! - GitHub API error Fail Closed

use std::{
  env, fs,
  os::unix::fs::PermissionsExt,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::atomic::{AtomicUsize, Ordering},
};

static COUNTER: AtomicUsize = AtomicUsize::new(0);

struct TempDir {
  path: PathBuf,
}

impl TempDir {
  fn new(prefix: &str) -> Self {
    let seq = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = env::temp_dir().join(format!("fraktory-bug-pr-mbt-{prefix}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("create temp dir");
    Self { path }
  }
}

impl Drop for TempDir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.path);
  }
}

fn xtask_bin() -> &'static str {
  env!("CARGO_BIN_EXE_xtask")
}

fn write_gh_stub(bin_dir: &Path, script: &str) {
  fs::create_dir_all(bin_dir).expect("create bin dir");
  let gh_path = bin_dir.join("gh");
  fs::write(&gh_path, script).expect("write gh stub");
  let mut perms = fs::metadata(&gh_path).expect("stat gh").permissions();
  perms.set_mode(0o755);
  fs::set_permissions(&gh_path, perms).expect("chmod gh");
}

fn init_git_repo_with_diff(repo_dir: &Path, changed_rel_path: &str) -> (String, String) {
  fs::create_dir_all(repo_dir).expect("create repo dir");
  let run_git = |args: &[&str]| {
    let out = Command::new("git")
      .current_dir(repo_dir)
      .env("GIT_AUTHOR_NAME", "Test")
      .env("GIT_AUTHOR_EMAIL", "test@example.com")
      .env("GIT_COMMITTER_NAME", "Test")
      .env("GIT_COMMITTER_EMAIL", "test@example.com")
      .args(args)
      .output()
      .expect("run git");
    assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
  };

  run_git(&["init", "-b", "main"]);
  fs::write(repo_dir.join("README.md"), "base\n").expect("write README");
  run_git(&["add", "README.md"]);
  run_git(&["commit", "-m", "base"]);
  let base_sha = run_git(&["rev-parse", "HEAD"]);

  let target = repo_dir.join(changed_rel_path);
  if let Some(parent) = target.parent() {
    fs::create_dir_all(parent).expect("create parent");
  }
  fs::write(&target, "// regression test\n").expect("write changed file");
  run_git(&["add", changed_rel_path]);
  run_git(&["commit", "-m", "fix bug and add regression test"]);
  let head_sha = run_git(&["rev-parse", "HEAD"]);
  (base_sha, head_sha)
}

fn run_bug_pr_mbt(bin_dir: &Path, args: &[&str]) -> Output {
  let old_path = env::var("PATH").unwrap_or_default();
  let new_path = format!("{}:{old_path}", bin_dir.display());
  Command::new(xtask_bin())
    .arg("bug-pr-mbt")
    .args(args)
    .env("PATH", new_path)
    .env_remove("GITHUB_STEP_SUMMARY")
    .output()
    .expect("run xtask bug-pr-mbt")
}

fn pr_graphql_json(
  number: u64,
  title: &str,
  body: &str,
  created_at: &str,
  head_oid: &str,
  pr_labels: &[&str],
  closing_issues: &[(u64, &str, &[&str])],
) -> String {
  let pr_label_nodes: Vec<String> = pr_labels.iter().map(|l| format!(r#"{{"name":"{l}"}}"#)).collect();
  let closing_nodes: Vec<String> = closing_issues
    .iter()
    .map(|(num, repo, labels)| {
      let lnodes: Vec<String> = labels.iter().map(|l| format!(r#"{{"name":"{l}"}}"#)).collect();
      format!(
        r#"{{"number":{num},"repository":{{"nameWithOwner":"{repo}"}},"labels":{{"totalCount":{},"nodes":[{}]}}}}"#,
        lnodes.len(),
        lnodes.join(",")
      )
    })
    .collect();
  let body_escaped = body.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n");
  let title_escaped = title.replace('\\', "\\\\").replace('"', "\\\"");
  format!(
    r#"{{"data":{{"repository":{{"nameWithOwner":"fraktor-io/fraktory","defaultBranchRef":{{"name":"main"}},"pullRequest":{{"number":{number},"title":"{title_escaped}","body":"{body_escaped}","createdAt":"{created_at}","baseRefName":"main","headRefOid":"{head_oid}","labels":{{"totalCount":{},"nodes":[{}]}},"closingIssuesReferences":{{"totalCount":{},"pageInfo":{{"hasNextPage":false,"endCursor":null}},"nodes":[{}]}}}}}}}}}}"#,
    pr_label_nodes.len(),
    pr_label_nodes.join(","),
    closing_nodes.len(),
    closing_nodes.join(",")
  )
}

#[test]
fn merge_group_non_bug_pr_exits_zero_never_exit_2() {
  let tmp = TempDir::new("mg-non-bug");
  let bin = tmp.path.join("bin");
  let json = pr_graphql_json(140, "docs: update readme", "Just docs.", "2026-12-09T01:00:00Z", "abc123", &[], &[]);
  let repo = tmp.path.join("repo");
  let (base, head) = init_git_repo_with_diff(&repo, "docs/readme.md");
  let queue = format!(
    r#"[{{"baseCommit":{{"oid":"{base}"}},"headCommit":{{"oid":"{head}"}},"pullRequest":{{"number":140,"commits":{{"totalCount":1}},"body":""}}}}]"#
  );
  write_gh_stub(
    &bin,
    &format!(
      r#"#!/usr/bin/env bash
case "$*" in
  *mergeQueue*) printf '%s' '{queue}' ;;
  *) printf '%s' '{json}' ;;
esac
"#
    ),
  );

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "merge_group",
      "--repo",
      "fraktor-io/fraktory",
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().unwrap(),
      "--base",
      &base,
      "--head",
      &head,
      "--head-ref",
      "refs/heads/gh-readonly-queue/main/pr-140-deadbeef",
    ],
  );
  assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn merge_group_checks_both_prs_and_rejects_an_unmatched_ref() {
  let tmp = TempDir::new("mg-stacked");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base, middle) = init_git_repo_with_diff(&repo, "docs/readme.md");
  assert!(Command::new("git")
    .current_dir(&repo)
    .args([
      "-c",
      "user.name=Test",
      "-c",
      "user.email=test@example.com",
      "-c",
      "commit.gpgsign=false",
      "commit",
      "--allow-empty",
      "-qm",
      "second"
    ])
    .status()
    .unwrap()
    .success());
  let head =
    String::from_utf8(Command::new("git").current_dir(&repo).args(["rev-parse", "HEAD"]).output().unwrap().stdout)
      .unwrap();
  let head = head.trim();
  let queue = format!(
    r#"[{{"baseCommit":{{"oid":"{base}"}},"headCommit":{{"oid":"{middle}"}},"pullRequest":{{"number":140,"commits":{{"totalCount":1}},"body":""}}}},
    {{"baseCommit":{{"oid":"{middle}"}},"headCommit":{{"oid":"{head}"}},"pullRequest":{{"number":141,"commits":{{"totalCount":1}},"body":""}}}}]"#
  );
  let first = pr_graphql_json(140, "docs: first", "", "2026-12-09T01:00:00Z", "abc123", &[], &[]);
  let second = pr_graphql_json(141, "docs: second", "", "2026-12-09T01:00:00Z", "def456", &[], &[]);
  write_gh_stub(
    &bin,
    &format!(
      r#"#!/bin/sh
case "$*" in
  *mergeQueue*) printf '%s' '{queue}' ;;
  *number=140*) printf '%s' '{first}' ;;
  *number=141*) printf '%s' '{second}' ;;
  *) exit 1 ;;
esac
"#
    ),
  );
  let run = |head_ref: &str| {
    run_bug_pr_mbt(
      &bin,
      &[
        "judge",
        "--event",
        "merge_group",
        "--repo",
        "fraktor-io/fraktory",
        "--since",
        "2026-12-09T00:00:00Z",
        "--root",
        repo.to_str().unwrap(),
        "--base",
        &base,
        "--head",
        head,
        "--head-ref",
        head_ref,
      ],
    )
  };
  let out = run("refs/heads/gh-readonly-queue/main/pr-141-deadbeef");
  assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
  let report = String::from_utf8(out.stdout).unwrap();
  assert!(report.contains("PR #140") && report.contains("PR #141"), "{report}");
  assert_eq!(run("refs/heads/main").status.code(), Some(2));
}

#[test]
fn triage_skips_non_bug_pr_and_ignores_backtick_fenced_and_other_repo_refs() {
  let tmp = TempDir::new("triage-negative");
  let bin = tmp.path.join("bin");
  let gh_output = tmp.path.join("github_output.txt");
  let body = "Example `Closes #999` and other repo Closes https://github.com/fraktor-io/other/issues/924\n```md\nFixes #888\n```\n";
  let json = pr_graphql_json(141, "chore: tidy", body, "2026-12-09T02:00:00Z", "deadbeef", &[], &[]);
  // If the parser mistakenly tried to query #999, #888, or #924 via ISSUE_LABELS_QUERY, this stub would fail!
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"issueOrPullRequest(\"* ]]; then echo 'unexpected issue query' >&2; exit 1; fi\nprintf '%s' '{json}'\n"
    ),
  );

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "triage",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "141",
      "--expect-head",
      "deadbeef",
      "--since",
      "2026-12-09T00:00:00Z",
      "--github-output",
      gh_output.to_str().expect("utf8"),
    ],
  );
  assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
  let output_content = fs::read_to_string(&gh_output).expect("read github output");
  assert!(output_content.contains("judge=false"), "expected judge=false, got: {output_content}");
}

#[test]
fn full_url_same_repo_closing_bug_issue_triggers_shift_left_enforcement() {
  let tmp = TempDir::new("full-url-bug");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  // closingIssuesReferences is empty, but PR body contains full same-repo URL `Closes https://github.com/fraktor-io/fraktory/issues/123`
  let pr_json = pr_graphql_json(
    142,
    "fix: handle edge case",
    "Closes https://github.com/fraktor-io/fraktory/issues/123\n\nNo shift-left section.",
    "2026-12-09T03:00:00Z",
    &head_sha,
    &[],
    &[],
  );
  let issue_json = r#"{"data":{"repository":{"issueOrPullRequest":{"__typename":"Issue","number":123,"labels":{"totalCount":1,"nodes":[{"name":"bug"}]}}}}}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"issueOrPullRequest(\"* ]]; then printf '%s' '{issue_json}'; else printf '%s' '{pr_json}'; fi\n"
    ),
  );

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "142",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  // Day-1 fail because shift-left section is missing!
  assert_eq!(
    out.status.code(),
    Some(1),
    "stdout: {}\nstderr: {}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

#[test]
fn bug_pr_with_valid_shift_left_section_and_diff_evidence_passes() {
  let tmp = TempDir::new("valid-shift-left");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  let body = "\
Closes #123

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: `tests/regression.rs` に回帰テストを追加
";
  let pr_json = pr_graphql_json(
    143,
    "fix: valid shift-left",
    body,
    "2026-12-09T03:00:00Z",
    &head_sha,
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json}'\n"));

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "143",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(0),
    "stdout: {}\nstderr: {}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

#[test]
fn since_cutoff_grandfathers_older_bug_pr_and_fails_closed_on_invalid_timestamp() {
  let tmp = TempDir::new("since-cutoff");
  let bin = tmp.path.join("bin");
  let pr_json = pr_graphql_json(
    144,
    "fix: older bug pr",
    "Closes #123 without shift-left",
    "2026-12-08T23:59:59Z",
    "aaa111",
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json}'\n"));

  // Before cutoff -> grandfathered (exit 0)
  let before = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "144",
      "--since",
      "2026-12-09T00:00:00Z",
    ],
  );
  assert_eq!(before.status.code(), Some(0), "stdout: {}", String::from_utf8_lossy(&before.stdout));

  // Invalid --since timestamp -> Fail Closed (exit 2)
  let invalid = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "144",
      "--since",
      "not-a-timestamp",
    ],
  );
  assert_eq!(invalid.status.code(), Some(2), "stdout: {}", String::from_utf8_lossy(&invalid.stdout));
}

#[test]
fn github_api_failure_fails_closed_with_exit_2() {
  let tmp = TempDir::new("api-fail");
  let bin = tmp.path.join("bin");
  write_gh_stub(&bin, "#!/usr/bin/env bash\necho 'HTTP 502 Bad Gateway' >&2\nexit 1\n");

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "145",
      "--since",
      "2026-12-09T00:00:00Z",
    ],
  );
  assert_eq!(out.status.code(), Some(2));
}

#[test]
fn not_found_issue_or_pr_reference_skips_cleanly_while_other_graphql_error_fails_closed() {
  let tmp = TempDir::new("not-found-b1");
  let bin = tmp.path.join("bin");
  let gh_output = tmp.path.join("github_output.txt");

  // Case 1: GraphQL returns NOT_FOUND + exit 1 for non-existent issue #99999 -> must skip cleanly (exit 0).
  let pr_json = pr_graphql_json(
    146,
    "fix: references nonexistent #99999",
    "Fixes #99999",
    "2026-12-09T03:00:00Z",
    "head146",
    &[],
    &[],
  );
  let not_found_json = r#"{"data":{"repository":{"issueOrPullRequest":null}},"errors":[{"type":"NOT_FOUND","path":["repository","issueOrPullRequest"],"message":"Could not resolve to an issue or pull request with the number of 99999."}]}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"issueOrPullRequest(\"* ]]; then printf '%s' '{not_found_json}'; exit 1; else printf '%s' '{pr_json}'; fi\n"
    ),
  );
  let out = run_bug_pr_mbt(
    &bin,
    &[
      "triage",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "146",
      "--expect-head",
      "head146",
      "--since",
      "2026-12-09T00:00:00Z",
      "--github-output",
      gh_output.to_str().expect("utf8"),
    ],
  );
  assert_eq!(out.status.code(), Some(0), "stderr: {}", String::from_utf8_lossy(&out.stderr));
  let output_content = fs::read_to_string(&gh_output).expect("read github output");
  assert!(output_content.contains("judge=false"), "expected judge=false, got: {output_content}");

  // Case 2: Non-NOT_FOUND GraphQL error (FORBIDDEN) + exit 1 -> must still Fail Closed (exit 2).
  let forbidden_json = r#"{"data":null,"errors":[{"type":"FORBIDDEN","path":["repository","issueOrPullRequest"],"message":"Resource not accessible by integration"}]}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"issueOrPullRequest(\"* ]]; then printf '%s' '{forbidden_json}'; exit 1; else printf '%s' '{pr_json}'; fi\n"
    ),
  );
  let out_forbidden = run_bug_pr_mbt(
    &bin,
    &[
      "triage",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "146",
      "--expect-head",
      "head146",
      "--since",
      "2026-12-09T00:00:00Z",
    ],
  );
  assert_eq!(out_forbidden.status.code(), Some(2), "expected Fail Closed exit 2");
}

#[test]
fn workflow_dispatch_without_base_fetches_changed_files_via_graphql() {
  let tmp = TempDir::new("wf-dispatch");
  let bin = tmp.path.join("bin");
  let body = "\
Closes #123

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: ``tests/regression.rs`` に回帰テストを追加
";
  let pr_json = pr_graphql_json(
    147,
    "fix: workflow_dispatch check",
    body,
    "2026-12-09T03:00:00Z",
    "head147",
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  let files_json = r#"{"data":{"repository":{"pullRequest":{"headRefOid":"head147","files":{"totalCount":1,"pageInfo":{"hasNextPage":false,"endCursor":null},"nodes":[{"path":"tests/regression.rs"}]}}}}}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"files(first: 100\"* ]]; then printf '%s' '{files_json}'; else printf '%s' '{pr_json}'; fi\n"
    ),
  );

  // Notice: no --base or --head passed (matching workflow_dispatch)!
  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "workflow_dispatch",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "147",
      "--since",
      "2026-12-09T00:00:00Z",
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(0),
    "stdout: {}\nstderr: {}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

#[test]
fn cross_repo_same_issue_number_does_not_suppress_same_repo_bug_check() {
  let tmp = TempDir::new("cross-repo-same-num");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  // closingIssuesReferences contains other/repo#42 (non-bug), while PR body has `Closes #42` (same-repo bug).
  let pr_json = pr_graphql_json(
    148,
    "fix: cross-repo collision",
    "Closes #42\n\nNo shift-left section.",
    "2026-12-09T03:00:00Z",
    &head_sha,
    &[],
    &[(42, "other/repo", &[])],
  );
  let issue_json = r#"{"data":{"repository":{"issueOrPullRequest":{"__typename":"Issue","number":42,"labels":{"totalCount":1,"nodes":[{"name":"bug"}]}}}}}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"issueOrPullRequest(\"* ]]; then printf '%s' '{issue_json}'; else printf '%s' '{pr_json}'; fi\n"
    ),
  );

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "148",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(1),
    "expected same-repo #42 bug to be enforced (exit 1), stdout: {}",
    String::from_utf8_lossy(&out.stdout)
  );
}

#[test]
fn unclosed_html_comment_inside_fenced_code_block_does_not_hide_shift_left_section() {
  let tmp = TempDir::new("fence-html-comment");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  let body = "\
Closes #123

```html
<!-- unclosed comment inside code block
```

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: `tests/regression.rs` に回帰テストを追加
";
  let pr_json = pr_graphql_json(
    149,
    "fix: fence with unclosed html comment",
    body,
    "2026-12-09T03:00:00Z",
    &head_sha,
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json}'\n"));

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "149",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(0),
    "stdout: {}\nstderr: {}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

#[test]
fn triage_fails_closed_when_github_output_is_unwritable() {
  let tmp = TempDir::new("unwritable-output");
  let bin = tmp.path.join("bin");
  let pr_json = pr_graphql_json(150, "docs: ok", "No bug.", "2026-12-09T03:00:00Z", "head150", &[], &[]);
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json}'\n"));

  // Pass a directory path as --github-output so opening it for append fails.
  let out = run_bug_pr_mbt(
    &bin,
    &[
      "triage",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "150",
      "--expect-head",
      "head150",
      "--since",
      "2026-12-09T00:00:00Z",
      "--github-output",
      tmp.path.to_str().expect("utf8"),
    ],
  );
  assert_eq!(out.status.code(), Some(2), "expected Fail Closed exit 2 on unwritable GITHUB_OUTPUT");
}

#[test]
fn workflow_dispatch_files_head_oid_mismatch_fails_closed() {
  let tmp = TempDir::new("wf-dispatch-head-mismatch");
  let bin = tmp.path.join("bin");
  let body = "\
Closes #123

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: `tests/regression.rs` に回帰テストを追加
";
  let pr_json = pr_graphql_json(
    151,
    "fix: head changed during files fetch",
    body,
    "2026-12-09T03:00:00Z",
    "head151-old",
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  let files_json = r#"{"data":{"repository":{"pullRequest":{"headRefOid":"head151-new","files":{"totalCount":1,"pageInfo":{"hasNextPage":false,"endCursor":null},"nodes":[{"path":"tests/regression.rs"}]}}}}}"#;
  write_gh_stub(
    &bin,
    &format!(
      "#!/usr/bin/env bash\nif [[ \"$*\" == *\"files(first: 100\"* ]]; then printf '%s' '{files_json}'; else printf '%s' '{pr_json}'; fi\n"
    ),
  );

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "workflow_dispatch",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "151",
      "--since",
      "2026-12-09T00:00:00Z",
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(2),
    "expected Fail Closed exit 2 on headRefOid mismatch, stdout: {}",
    String::from_utf8_lossy(&out.stdout)
  );
}

#[test]
fn unclosed_html_comment_inside_inline_backticks_does_not_hide_shift_left_section() {
  let tmp = TempDir::new("inline-html-comment");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  let body = "\
Closes #123

Example: `<!--` inside inline code should not swallow the section below.

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: `tests/regression.rs` に回帰テストを追加
";
  let pr_json = pr_graphql_json(
    152,
    "fix: inline backtick with unclosed html comment",
    body,
    "2026-12-09T03:00:00Z",
    &head_sha,
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json}'\n"));

  let out = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "152",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out.status.code(),
    Some(0),
    "stdout: {}\nstderr: {}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
}

#[test]
fn escaped_backtick_does_not_open_code_span_or_bypass_html_comment() {
  let tmp = TempDir::new("escaped-backtick");
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base_sha, head_sha) = init_git_repo_with_diff(&repo, "tests/regression.rs");

  // Case 1: `\`<!-- ` ignored `tests/regression.rs` -->` must strip the real HTML comment so `tests/regression.rs` is not accepted.
  let body_comment = "\
Closes #123

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: \\`<!-- ` ignored `tests/regression.rs` -->
";
  let pr_json_comment = pr_graphql_json(
    153,
    "fix: escaped backtick before html comment",
    body_comment,
    "2026-12-09T03:00:00Z",
    &head_sha,
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json_comment}'\n"));

  let out_comment = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "153",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out_comment.status.code(),
    Some(1),
    "expected FAIL (exit 1) because path is inside HTML comment, stdout: {}",
    String::from_utf8_lossy(&out_comment.stdout)
  );

  // Case 2: `\`tests/regression.rs\`` has escaped backticks, not a code span -> must fail (exit 1).
  let body_escaped = "\
Closes #123

## 未然に防げなかった理由（シフトレフト）

- 段 #123: 試験の強さ
- 足す検査 #123: \\`tests/regression.rs\\`
";
  let pr_json_escaped = pr_graphql_json(
    154,
    "fix: escaped backtick around path",
    body_escaped,
    "2026-12-09T03:00:00Z",
    &head_sha,
    &["bug"],
    &[(123, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(&bin, &format!("#!/usr/bin/env bash\nprintf '%s' '{pr_json_escaped}'\n"));

  let out_escaped = run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "pull_request",
      "--repo",
      "fraktor-io/fraktory",
      "--number",
      "154",
      "--base",
      &base_sha,
      "--head",
      &head_sha,
      "--expect-head",
      &head_sha,
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
    ],
  );
  assert_eq!(
    out_escaped.status.code(),
    Some(1),
    "expected FAIL (exit 1) because backticks are escaped, stdout: {}",
    String::from_utf8_lossy(&out_escaped.stdout)
  );
}

fn commit_file_in_repo(repo_dir: &Path, rel_path: &str, message: &str) -> String {
  let target = repo_dir.join(rel_path);
  if let Some(parent) = target.parent() {
    fs::create_dir_all(parent).expect("create parent");
  }
  fs::write(&target, "// regression test\n").expect("write changed file");
  let run_git = |args: &[&str]| {
    let out = Command::new("git")
      .current_dir(repo_dir)
      .env("GIT_AUTHOR_NAME", "Test")
      .env("GIT_AUTHOR_EMAIL", "test@example.com")
      .env("GIT_COMMITTER_NAME", "Test")
      .env("GIT_COMMITTER_EMAIL", "test@example.com")
      .args(args)
      .output()
      .expect("run git");
    assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
  };
  run_git(&["add", rel_path]);
  run_git(&["-c", "commit.gpgsign=false", "commit", "-m", message]);
  run_git(&["rev-parse", "HEAD"])
}

fn bug_pr_shift_left_body(issue: u64, evidence_path: &str) -> String {
  format!(
    "Closes #{issue}\n\n## 未然に防げなかった理由（シフトレフト）\n\n- 段 #{issue}: 試験の強さ\n- 足す検査 #{issue}: `{evidence_path}` に回帰テストを追加\n"
  )
}

fn run_two_queued_bug_prs(
  prefix: &str,
  pr1_changed: &str,
  pr2_changed: &str,
  pr1_evidence: &str,
  pr2_evidence: &str,
) -> Output {
  let tmp = TempDir::new(prefix);
  let bin = tmp.path.join("bin");
  let repo = tmp.path.join("repo");
  let (base, middle) = init_git_repo_with_diff(&repo, pr1_changed);
  let head = commit_file_in_repo(&repo, pr2_changed, "fix second bug and add regression test");

  let queue = format!(
    r#"[{{"baseCommit":{{"oid":"{base}"}},"headCommit":{{"oid":"{middle}"}},"pullRequest":{{"number":201,"commits":{{"totalCount":1}},"body":""}}}},
    {{"baseCommit":{{"oid":"{middle}"}},"headCommit":{{"oid":"{head}"}},"pullRequest":{{"number":202,"commits":{{"totalCount":1}},"body":""}}}}]"#
  );
  let first = pr_graphql_json(
    201,
    "fix: first queued bug pr",
    &bug_pr_shift_left_body(101, pr1_evidence),
    "2026-12-09T01:00:00Z",
    &middle,
    &["bug"],
    &[(101, "fraktor-io/fraktory", &["bug"])],
  );
  let second = pr_graphql_json(
    202,
    "fix: second queued bug pr",
    &bug_pr_shift_left_body(102, pr2_evidence),
    "2026-12-09T02:00:00Z",
    &head,
    &["bug"],
    &[(102, "fraktor-io/fraktory", &["bug"])],
  );
  write_gh_stub(
    &bin,
    &format!(
      r#"#!/bin/sh
case "$*" in
  *mergeQueue*) printf '%s' '{queue}' ;;
  *number=201*) printf '%s' '{first}' ;;
  *number=202*) printf '%s' '{second}' ;;
  *) exit 1 ;;
esac
"#
    ),
  );

  run_bug_pr_mbt(
    &bin,
    &[
      "judge",
      "--event",
      "merge_group",
      "--repo",
      "fraktor-io/fraktory",
      "--since",
      "2026-12-09T00:00:00Z",
      "--root",
      repo.to_str().expect("utf8"),
      "--base",
      &base,
      "--head",
      &head,
      "--head-ref",
      "refs/heads/gh-readonly-queue/main/pr-202-deadbeef",
    ],
  )
}

#[test]
fn merge_group_two_bug_prs_with_own_changed_files_pass() {
  let path_a = "crates/fraktory-domain/tests/foo_mbt.rs";
  let path_b = "crates/fraktory-domain/tests/bar_mbt.rs";

  let out = run_two_queued_bug_prs("mg-two-bugs-pass", path_a, path_b, path_a, path_b);
  let stdout = String::from_utf8_lossy(&out.stdout);
  let stderr = String::from_utf8_lossy(&out.stderr);
  assert_eq!(out.status.code(), Some(0), "stdout: {stdout}\nstderr: {stderr}");
  assert!(stdout.contains("PR #201") && stdout.contains("PR #202"), "expected both PRs in report: {stdout}");
  assert!(stdout.contains("| #101 | PASS |") && stdout.contains("| #102 | PASS |"), "stdout: {stdout}");
}

#[test]
fn merge_group_two_bug_prs_reject_cross_pr_changed_file_evidence() {
  let path_a = "crates/fraktory-domain/tests/foo_mbt.rs";
  let path_b = "crates/fraktory-domain/tests/bar_mbt.rs";

  // Case (a): PR #202 cites path_a (changed only by PR #201).
  let out_pr2_cites_pr1 = run_two_queued_bug_prs("mg-two-bugs-pr2-cross", path_a, path_b, path_a, path_a);
  let stdout_a = String::from_utf8_lossy(&out_pr2_cites_pr1.stdout);
  let stderr_a = String::from_utf8_lossy(&out_pr2_cites_pr1.stderr);
  assert_eq!(out_pr2_cites_pr1.status.code(), Some(1), "stdout: {stdout_a}\nstderr: {stderr_a}");
  assert!(stdout_a.contains("PR #201") && stdout_a.contains("PR #202"), "stdout: {stdout_a}");
  assert!(stdout_a.contains("| #101 | PASS |"), "expected PR #201 to pass: {stdout_a}");
  assert!(
    stdout_a.contains("| #102 | FAIL |") && stdout_a.contains("差分ファイルパス"),
    "expected PR #202 to fail due to out-of-PR changed file path: {stdout_a}"
  );

  // Case (b): PR #201 cites path_b (changed only by PR #202).
  let out_pr1_cites_pr2 = run_two_queued_bug_prs("mg-two-bugs-pr1-cross", path_a, path_b, path_b, path_b);
  let stdout_b = String::from_utf8_lossy(&out_pr1_cites_pr2.stdout);
  let stderr_b = String::from_utf8_lossy(&out_pr1_cites_pr2.stderr);
  assert_eq!(out_pr1_cites_pr2.status.code(), Some(1), "stdout: {stdout_b}\nstderr: {stderr_b}");
  assert!(stdout_b.contains("PR #201") && stdout_b.contains("PR #202"), "stdout: {stdout_b}");
  assert!(
    stdout_b.contains("| #101 | FAIL |") && stdout_b.contains("差分ファイルパス"),
    "expected PR #201 to fail due to out-of-PR changed file path: {stdout_b}"
  );
  assert!(stdout_b.contains("| #102 | PASS |"), "expected PR #202 to pass: {stdout_b}");
}
