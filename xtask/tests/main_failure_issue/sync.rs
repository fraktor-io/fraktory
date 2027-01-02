//! `sync` and `verify` on a stub of `gh`, and the workflow that runs them.

use std::{
  env, fs,
  path::PathBuf,
  process::{Command, Output},
};

use serde_json::{json, Value};
use xtask_testkit::write_executable;

use super::{repository, stderr, Sandbox};

/// Logs its arguments, prints the file of the endpoint, and fails when that file is missing or has a `.fail` beside it.
const STUB: &str = r#"#!/bin/sh
printf '%s\037' "$@" >> "$STUB/calls"; printf '\036' >> "$STUB/calls"
for endpoint; do :; done
case "$endpoint" in
  */jobs\?*) file=jobs ;;
  */annotations\?*) file=${endpoint%/annotations*}; file=annotations-${file##*/} ;;
  */comments\?*) file=${endpoint%/comments*}; file=comments-${file##*/} ;;
  */compare/*) file=${endpoint##*/}; file=compare-${file%%...*} ;;
  */issues\?*) file=issues ;;
  */comments) file=comment ;;
  */issues) file=create ;;
  *) file=close ;;
esac
cat "$STUB/$file" && [ ! -e "$STUB/$file.fail" ]
"#;

const A: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const B: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const C: &str = "cccccccccccccccccccccccccccccccccccccccc";
const T1: &str = "2026-12-31T01:00:00Z";
const T2: &str = "2026-12-31T02:00:00Z";
const T3: &str = "2026-12-31T03:00:00Z";
/// Annotations that GitHub adds to a job with the conclusion `cancelled`, whether it ran out of time or was cancelled.
const TIMEOUT: &str = "The job has exceeded the maximum execution time of 30m0s";
const SUPERSEDED: &str = "Canceling since a higher priority waiting request for CI-main exists";
const BY_HAND: &str = "The run was canceled by @user.";
const STOPPED: &str = "The operation was canceled.";
/// What an issue or a comment says of a cancelled job whose annotations give no known reason.
const UNCLEAR: &str = "取り消しの理由を分類できませんでした";
const COMMENT: &str = "POST issues/42/comments";
const CLOSE: &str = "PATCH issues/42";

/// What the stub answers, as one file for each endpoint.
struct GitHub(Sandbox);

impl GitHub {
  /// A run whose job finished at `T2`, and no issues.
  fn new(conclusion: &str) -> Self {
    let github = Self(Sandbox::empty());
    github.executable("gh", STUB);
    github
      .jobs(&[job(conclusion, T2)])
      .issues(&[])
      .put("create", &json!({"number": 901, "user": bot()}))
      .put("comment", &json!({"user": bot()}))
      .put("close", &json!({"state": "closed"}))
  }

  /// Puts a program ahead of the one in `PATH`.
  fn executable(&self, name: &str, script: &str) {
    write_executable(&self.path(name), script);
  }

  fn path(&self, file: &str) -> PathBuf {
    self.0 .0.join(file)
  }

  fn put(self, file: &str, response: &Value) -> Self {
    fs::write(self.path(file), response.to_string()).expect("write a response");
    self
  }

  fn jobs(self, jobs: &[Value]) -> Self {
    self.put("jobs", &json!([{"jobs": []}, {"jobs": jobs}]))
  }

  /// The issues on the second page, after a full page of pull requests.
  fn issues(self, issues: &[Value]) -> Self {
    self.put("issues", &json!([vec![json!({"number": 1, "pull_request": {}}); 100], issues]))
  }

  fn comments(self, number: u64, comments: &[Value]) -> Self {
    self.put(&format!("comments-{number}"), &json!([[], comments]))
  }

  /// The annotations of the job on the second page.
  fn annotations(self, job_id: u64, annotations: &[Value]) -> Self {
    self.put(&format!("annotations-{job_id}"), &json!([[], annotations]))
  }

  /// With issue 42, whatever `issue` looks like.
  fn with_issue(conclusion: &str, issue: Value, comments: &[Value]) -> Self {
    Self::new(conclusion).issues(&[issue]).comments(42, comments)
  }

  fn compare(self, base: &str, status: &str) -> Self {
    self.put(&format!("compare-{base}"), &json!({"status": status}))
  }

  /// Runs the command for attempt 1 of run 10 on `B`.
  fn run(&self, args: &[&str], variables: &[(&str, &str)]) -> Output {
    let _ = fs::remove_file(self.path("calls"));
    Command::new(env!("CARGO_BIN_EXE_xtask"))
      .args(["main-failure-issue"].iter().chain(args))
      .current_dir(repository())
      .env("PATH", format!("{}:{}", self.path("").display(), env::var("PATH").expect("PATH")))
      .envs([("STUB", self.path("")), ("GITHUB_STEP_SUMMARY", self.path("summary"))])
      .envs([("GITHUB_REPOSITORY", "owner/name"), ("WORKFLOW_RUN_ID", "10"), ("WORKFLOW_RUN_ATTEMPT", "1")])
      .envs([("WORKFLOW_NAME", "CI"), ("WORKFLOW_EVENT", "push"), ("WORKFLOW_HEAD_BRANCH", "main")])
      .envs([("WORKFLOW_HEAD_SHA", B), ("WORKFLOW_RUN_URL", "https://example.com/run/10")])
      .envs([("VERIFY_CONCLUSION", "failure"), ("VERIFY_JOB_NAME", "probe"), ("VERIFY_HEAD_SHA", B)])
      .envs(variables.iter().copied())
      .output()
      .expect("xtask runs")
  }

  fn calls(&self) -> Vec<Vec<String>> {
    let calls = fs::read_to_string(self.path("calls")).unwrap_or_default();
    calls.split_terminator('\u{1e}').map(|call| call.split_terminator('\u{1f}').map(str::to_owned).collect()).collect()
  }

  /// The method and the path of each call that changes GitHub.
  fn writes(&self) -> Vec<String> {
    let path = |call: &[String]| call.last().expect("endpoint").replace("repos/owner/name/", "");
    self.calls().iter().filter(|call| call[1] == "--method").map(|call| format!("{} {}", call[2], path(call))).collect()
  }

  /// The body of the last write that has one.
  fn body(&self) -> String {
    let arguments = self.calls().concat();
    arguments.iter().rev().find_map(|argument| argument.strip_prefix("body=")).expect("body").to_owned()
  }

  fn assert_writes(&self, variables: &[(&str, &str)], writes: &[&str], case: &str) {
    let output = self.run(&["sync"], variables);
    assert!(output.status.success(), "{case}: {}", stderr(&output));
    assert_eq!(self.writes(), writes, "{case}");
  }

  /// Checks that the command fails for `cause`, after only `writes`.
  fn assert_fails(&self, args: &[&str], variables: &[(&str, &str)], writes: &[&str], cause: &str) {
    let output = self.run(args, variables);
    assert_eq!(output.status.code(), Some(2), "{cause}: {}", stderr(&output));
    assert!(stderr(&output).contains(cause), "{cause}: {}", stderr(&output));
    assert_eq!(self.writes(), writes, "{cause}");
  }
}

fn bot() -> Value {
  json!({"login": "github-actions[bot]", "id": 41_898_282, "type": "Bot"})
}

fn job(conclusion: &str, completed_at: &str) -> Value {
  json!({"name": "Rust checks", "status": "completed", "conclusion": conclusion, "completed_at": completed_at,
    "html_url": "https://example.com/job/7"})
}

/// A cancelled job, with the fields that only such a job needs.
fn cancelled(id: u64, steps: usize) -> Value {
  let step = json!({"name": "Set up job", "status": "completed", "conclusion": "success", "number": 1});
  let job = with(job("cancelled", T2), "id", Some(json!(id)));
  with(job, "steps", Some(json!(vec![step; steps])))
}

fn annotation(level: &str, message: &str) -> Value {
  json!({"path": ".github", "start_line": 1, "start_column": null, "end_line": 1, "end_column": null,
    "annotation_level": level, "title": "", "message": message, "raw_details": ""})
}

/// `value` with the key set, or removed for `None`.
fn with(mut value: Value, key: &str, field: Option<Value>) -> Value {
  let fields = value.as_object_mut().expect("object");
  match field {
    | Some(field) => fields.insert(key.to_owned(), field),
    | None => fields.remove(key),
  };
  value
}

fn fields(sha: &str, run_id: u64, completed_at: &str) -> Value {
  json!({"v": 1, "workflow": "CI", "job": "Rust checks", "sha": sha, "run_id": run_id, "run_attempt": 1,
    "completed_at": completed_at})
}

/// The marker of a comment of the given kind, or of an issue for `None`.
fn marker(kind: Option<&str>, fields: Value) -> String {
  match kind {
    | Some(kind) => format!("<!-- fraktory:main-failure-issue-event {} -->", with(fields, "kind", Some(json!(kind)))),
    | None => format!("<!-- fraktory:main-failure-issue {fields} -->"),
  }
}

fn issue(number: u64, state: &str, sha: &str, run_id: u64, completed_at: &str) -> Value {
  json!({"number": number, "state": state, "user": bot(), "body": marker(None, fields(sha, run_id, completed_at))})
}

fn event(kind: &str, sha: &str, run_id: u64, completed_at: &str) -> Value {
  json!({"user": bot(), "body": marker(Some(kind), fields(sha, run_id, completed_at)) + "\r\n\r\ntext"})
}

/// Copies of an issue or a comment that only looks as if the bot had recorded `fields` in it.
fn forgeries(genuine: &Value, kind: Option<&str>, fields: &Value) -> Vec<Value> {
  let mut forgeries = vec![with(genuine.clone(), "user", None), with(genuine.clone(), "user", Some(Value::Null))];
  for (key, other) in [("login", json!("someone")), ("id", json!(1)), ("type", json!("User"))] {
    let users = [None, Some(other)].map(|value| with(bot(), key, value));
    forgeries.extend(users.map(|user| with(genuine.clone(), "user", Some(user))));
  }
  let line = marker(kind, fields.clone());
  let other = marker(kind, with(fields.clone(), "job", Some(json!("Lint"))));
  let texts = ["> LINE", "\nLINE", "```\nLINE\n```", "OTHER\nLINE", "LINE text", "text LINE", "LINELINE"];
  let mut bodies = texts.map(|text| text.replace("LINE", &line).replace("OTHER", &other)).to_vec();
  bodies.push(line.replace(" -->", ""));
  let invalid = json!({"v": [2, "1"], "workflow": ["", "Security"], "job": ["Rust\nchecks"], "run_attempt": [0],
    "sha": ["", A[1..], A.replace('a', "g")], "run_id": [0, "10"], "completed_at": ["2026-02-29T00:00:00Z"]});
  for (key, values) in invalid.as_object().expect("object") {
    let values = values.as_array().expect("values").iter().cloned().map(Some).chain([None]);
    bodies.extend(values.map(|value| marker(kind, with(fields.clone(), key, value))));
  }
  bodies.push(marker(kind, with(fields.clone(), "extra", Some(json!(1)))));
  // The last of two equal keys is the genuine one.
  let repeated = [r#""run_id":0"#, r#""run\u005fid":10"#, r#""sha":"\\\"""#, r#""kind":"recovery""#, r#""v":{"v":1}"#];
  bodies.extend(repeated.map(|field| line.replacen('{', &format!("{{{field},"), 1)));
  bodies.extend(kind.map(|_| marker(Some("reopened"), fields.clone())));
  forgeries.extend(bodies.into_iter().map(|body| with(genuine.clone(), "body", Some(json!(body)))));
  forgeries
}

#[test]
fn what_one_run_writes_is_recognized_by_the_next() {
  let named = |conclusion, at| with(job(conclusion, at), "name", Some(json!("a \"b: --> \"c\\")));
  let github = GitHub::new("").jobs(&[named("failure", "2026-12-31T11:00:00.5+09:00")]);
  github.assert_writes(&[], &["POST issues"], "first failure");
  let body = github.body();
  for text in ["`CI`", "a \"b: --> \"c\\", B, "https://example.com/job/7", "`failure`"] {
    assert!(body.contains(text), "{text}: {body}");
  }
  let opened = |body| json!({"number": 42, "state": "open", "user": bot(), "body": body, "pull_request": null});
  let github = github.issues(&[opened(body.replace("\\u003e", ">"))]);
  github.assert_writes(&[], &["POST issues"], "a marker with the end of the HTML comment inside");

  let github = github.issues(&[opened(body)]).comments(42, &[]);
  github.assert_writes(&[("WORKFLOW_RUN_ATTEMPT", "2")], &[], "a partial rerun reports the same execution");
  let github = github.jobs(&[named("timed_out", T3)]);
  github.assert_writes(&[], &[COMMENT], "the same run failed again");
  let commented = json!({"user": bot(), "body": github.body()});
  let github = github.comments(42, std::slice::from_ref(&commented));
  github.assert_writes(&[], &[], "the comment records the execution");

  let github = github.jobs(&[named("success", "2026-12-31T04:00:00Z")]);
  github.assert_writes(&[], &[COMMENT, CLOSE], "recovery");
  let recovered = json!({"user": bot(), "body": github.body()});
  let github = github.comments(42, &[commented, recovered]);
  github.assert_writes(&[], &[CLOSE], "the recovery was posted, but the issue is still open");
  github.assert_writes(&[("WORKFLOW_RUN_ID", "11")], &[COMMENT, CLOSE], "the recovery of another run");
}

#[test]
fn jobs_of_the_same_name_in_one_run_share_an_issue() {
  let jobs = [("failure", T1), ("failure", T2), ("failure", T1), ("success", T3), ("success", T3)];
  let github = GitHub::new("").jobs(&jobs.map(|(conclusion, completed_at)| job(conclusion, completed_at)));
  let writes = ["POST issues", "POST issues/901/comments"];
  github.assert_writes(&[], &writes, "two failures, a repeated one, and two successes that do not close the issue");
}

#[test]
fn a_success_closes_an_issue_only_when_no_job_of_the_same_name_failed_in_the_attempt() {
  let named = |job, name: &str| with(job, "name", Some(json!(name)));
  for (failed, message) in [
    (job("failure", T2), TIMEOUT),
    (job("timed_out", T2), TIMEOUT),
    (cancelled(101, 1), TIMEOUT),
    (cancelled(101, 1), STOPPED),
  ] {
    // The success completes after the failure, so its time alone would count as a recovery.
    let success = job("success", T3);
    for (jobs, order) in [([&failed, &success], "failed first"), ([&success, &failed], "success first")] {
      let case = format!("{order}, {message}: {failed}");
      let github = |github: GitHub, name: &str| {
        let jobs = jobs.map(|job| if *job == failed { named(job.clone(), name) } else { job.clone() });
        github.jobs(&jobs).annotations(101, &[annotation("failure", message)])
      };
      let with_issue = || GitHub::with_issue("", issue(42, "open", A, 9, T1), &[]).compare(A, "ahead");
      github(GitHub::new(""), "Rust checks").assert_writes(&[], &["POST issues"], &case);
      github(with_issue(), "Rust checks").assert_writes(&[], &[COMMENT], &case);

      let other = github(with_issue(), "Lint");
      let mut writes = vec![COMMENT, CLOSE];
      writes.insert(if order == "failed first" { 0 } else { 2 }, "POST issues");
      other.assert_writes(&[], &writes, &format!("another name, {case}"));
    }
  }
  // A cancellation by hand is not a failure.
  let jobs = [cancelled(101, 1), job("success", T3)];
  let github = GitHub::with_issue("", issue(42, "open", B, 9, T1), &[]).jobs(&jobs);
  github.annotations(101, &[annotation("failure", BY_HAND)]).assert_writes(&[], &[COMMENT, CLOSE], "cancelled by hand");
}

#[test]
fn every_conclusion_of_github_has_one_meaning() {
  for (conclusions, without_issue, with_issue) in [
    (&["failure", "action_required", "startup_failure", "timed_out"][..], &["POST issues"][..], &[COMMENT][..]),
    (&["success"], &[], &[COMMENT, CLOSE]),
    (&["skipped", "neutral"], &[], &[]),
  ] {
    for conclusion in conclusions {
      GitHub::new(conclusion).assert_writes(&[], without_issue, conclusion);
      let github = GitHub::with_issue(conclusion, issue(42, "open", A, 9, T1), &[]).compare(A, "ahead");
      github.assert_writes(&[("WORKFLOW_EVENT", "schedule")], with_issue, conclusion);
    }
  }
  GitHub::new("").jobs(&[]).assert_writes(&[], &[], "a run that failed before it had any job");
  for conclusion in ["stale", "FAILURE", ""] {
    GitHub::new(conclusion).assert_fails(&["sync"], &[], &[], "の conclusion を知りません");
  }
}

#[test]
fn a_cancelled_job_is_a_failure_unless_its_annotations_or_steps_show_a_cancellation() {
  let (timed_out, unclear) = (Some(("`timed_out`", false)), Some(("`cancelled`", true)));
  for (steps, level, messages, reported) in [
    (10, "failure", &[TIMEOUT, STOPPED][..], timed_out),
    (10, "failure", &[STOPPED, BY_HAND, SUPERSEDED, TIMEOUT], timed_out),
    (0, "failure", &[TIMEOUT], timed_out),
    (0, "failure", &[SUPERSEDED], None),
    (10, "failure", &[SUPERSEDED, STOPPED], None),
    (10, "failure", &[BY_HAND, STOPPED], None),
    (0, "failure", &[], None),
    (10, "failure", &[], unclear),
    (1, "failure", &[STOPPED], unclear),
    (1, "failure", &["The job was stopped for a new reason", STOPPED], unclear),
    (1, "warning", &[TIMEOUT], unclear),
    (1, "notice", &[BY_HAND, SUPERSEDED], unclear),
  ] {
    let case = format!("{steps} steps, {level}: {messages:?}");
    let annotations: Vec<_> = messages.iter().map(|message| annotation(level, message)).collect();
    let github = |github: GitHub| github.jobs(&[cancelled(101, steps)]).annotations(101, &annotations);
    let without_issue = github(GitHub::new(""));
    let with_issue = github(GitHub::with_issue("", issue(42, "open", A, 9, T1), &[]));
    for (github, write) in [(without_issue, "POST issues"), (with_issue, COMMENT)] {
      github.assert_writes(&[], &[write][..usize::from(reported.is_some())], &case);
      if let Some((label, is_unclear)) = reported {
        let body = github.body();
        assert!(body.contains(&format!("結果: {label}")) && body.contains(UNCLEAR) == is_unclear, "{case}: {body}");
      }
    }
  }
}

#[test]
fn only_the_annotations_of_the_cancelled_job_are_read() {
  let named = |job, id: u64, name: &str| with(with(job, "id", Some(json!(id))), "name", Some(json!(name)));
  let jobs = [
    named(job("success", T2), 102, "Lint"),
    cancelled(101, 1),
    named(job("failure", T2), 103, "Docs"),
    named(job("timed_out", T2), 104, "Model"),
    named(job("skipped", T2), 105, "Gate"),
    with(named(job("cancelled", T2), 106, "Unfinished"), "status", Some(json!("in_progress"))),
  ];
  let github = GitHub::new("").jobs(&jobs).annotations(101, &[annotation("failure", BY_HAND)]);
  github.assert_writes(&[], &["POST issues", "POST issues"], "the failure and the timeout");
  let reads: Vec<_> = github.calls().iter().filter(|call| call[1] != "--method").map(|call| call.join(" ")).collect();
  let paths = [
    "actions/runs/10/attempts/1/jobs?per_page=100",
    "check-runs/101/annotations?per_page=100",
    "issues?state=all&creator=github-actions%5Bbot%5D&per_page=100",
  ];
  assert_eq!(reads, paths.map(|path| format!("api --paginate --slurp repos/owner/name/{path}")));
}

#[test]
fn a_cancelled_job_that_cannot_be_classified_for_certain_fails_before_any_write() {
  // The failure comes first, and would open an issue.
  let github = |cancelled: Value| {
    let failed = with(job("failure", T2), "name", Some(json!("Lint")));
    GitHub::new("").jobs(&[failed, cancelled]).annotations(101, &[annotation("failure", TIMEOUT)])
  };
  github(cancelled(101, 1)).assert_writes(&[], &["POST issues", "POST issues"], "readable");
  for (key, values) in [
    ("id", [None, Some(Value::Null), Some(json!(0)), Some(json!(-1)), Some(json!(1.5)), Some(json!("101"))]),
    ("steps", [None, Some(Value::Null), Some(json!(0)), Some(json!({})), Some(json!("")), Some(json!(false))]),
  ] {
    for value in values {
      let github = github(with(cancelled(101, 1), key, value));
      github.assert_fails(&["sync"], &[], &[], &format!("{key} が読めません"));
      assert_eq!(github.calls().len(), 1, "{key}: only the jobs are read");
    }
  }
  let good = annotation("failure", TIMEOUT);
  for key in ["annotation_level", "message"] {
    for value in [None, Some(Value::Null), Some(json!(1))] {
      let github = github(cancelled(101, 1)).annotations(101, &[good.clone(), with(good.clone(), key, value)]);
      github.assert_fails(&["sync"], &[], &[], &format!("{key} が読めません"));
    }
  }
  for response in [json!([[good, null]]), json!([[good], {}]), json!([["text"]]), json!([]), json!({"message": "x"})] {
    let github = github(cancelled(101, 1)).put("annotations-101", &response);
    github.assert_fails(&["sync"], &[], &[], "の応答がオブジェクトの一覧ではありません");
  }
  let github = github(cancelled(101, 1));
  fs::write(github.path("annotations-101"), "[[").expect("write");
  github.assert_fails(&["sync"], &[], &[], "の応答が JSON ではありません");
  let github = github.annotations(101, &[good]);
  fs::write(github.path("annotations-101.fail"), "").expect("write");
  github.assert_fails(&["sync"], &[], &[], "gh api repos/owner/name/check-runs/101/annotations");
}

#[test]
fn an_issue_that_the_bot_did_not_write_is_left_alone() {
  let genuine = issue(42, "open", B, 9, T1);
  GitHub::with_issue("success", genuine.clone(), &[]).assert_writes(&[], &[COMMENT, CLOSE], "genuine");
  for forged in forgeries(&genuine, None, &fields(B, 9, T1)) {
    let case = forged.to_string();
    GitHub::new("success").issues(std::slice::from_ref(&forged)).assert_writes(&[], &[], &case);
    GitHub::new("failure").issues(&[forged]).assert_writes(&[], &["POST issues"], &case);
  }
}

#[test]
fn a_comment_that_the_bot_did_not_write_records_nothing() {
  let genuine = event("failure", B, 10, T2);
  let github = |comment| GitHub::with_issue("failure", issue(42, "open", A, 9, T1), &[comment]);
  github(genuine.clone()).assert_writes(&[], &[], "genuine");
  for forged in forgeries(&genuine, Some("failure"), &fields(B, 10, T2)) {
    github(forged.clone()).assert_writes(&[], &[COMMENT], &forged.to_string());
  }
}

#[test]
fn a_failure_that_a_closed_issue_records_is_not_reported_again() {
  let in_body = GitHub::with_issue("failure", issue(42, "closed", B, 10, T2), &[]);
  let in_comment = GitHub::with_issue("failure", issue(42, "closed", A, 9, T1), &[event("failure", B, 10, T2)]);
  for github in [in_body, in_comment] {
    github.assert_writes(&[], &[], "recorded on the last page");
    let calls: Vec<_> = github.calls().iter().map(|call| call.join(" ").replace("repos/owner/name/", "")).collect();
    let paths = [
      "actions/runs/10/attempts/1/jobs?per_page=100",
      "issues?state=all&creator=github-actions%5Bbot%5D&per_page=100",
      "issues/42/comments?per_page=100",
    ];
    assert_eq!(calls, paths.map(|path| format!("api --paginate --slurp {path}")));
  }
  let other_run = GitHub::with_issue("failure", issue(42, "closed", B, 9, T2), &[]);
  other_run.assert_writes(&[], &["POST issues"], "another run that completed at the same time");
}

#[test]
fn an_issue_closes_only_when_the_success_follows_every_failure() {
  let closed = &[COMMENT, CLOSE][..];
  // The issue was opened for `C`, and then an older run failed on `A`, which the success on `B` follows.
  let orders = [("ahead", T3, 2), ("identical", T1, 2), ("identical", T2, 0), ("behind", T1, 0), ("diverged", T1, 0)];
  for (c, failed_at, writes) in orders {
    let github = GitHub::with_issue("success", issue(42, "open", C, 9, failed_at), &[event("failure", A, 8, T3)]);
    github.compare(A, "ahead").compare(C, c).assert_writes(&[], &closed[..writes], c);
  }
  for (failed_at, writes) in [(T1, closed), (T2, &[]), (T3, &[])] {
    let same_commit = event("failure", &B.to_uppercase(), 8, failed_at);
    let github = GitHub::with_issue("success", issue(42, "open", C, 9, T1), &[same_commit]).compare(C, "ahead");
    github.assert_writes(&[], writes, failed_at);
  }
  let github = GitHub::with_issue("success", issue(42, "open", C, 9, T1), &[]);
  github.assert_fails(&["sync"], &[], &[], &format!("gh api repos/owner/name/compare/{C}...{B}"));
  let github = github.compare(C, "unknown");
  github.assert_fails(&["sync"], &[], &[], "比較の status が読めません");
  github.put(&format!("compare-{C}"), &json!({})).assert_fails(&["sync"], &[], &[], "比較の status が読めません");
}

#[test]
fn a_success_delivered_again_does_not_close_the_issue_of_a_later_failure() {
  let issues = [issue(42, "closed", B, 9, T1), issue(43, "open", B, 11, T3)];
  let github = GitHub::new("success").issues(&issues).comments(42, &[event("recovery", B, 10, T2)]).comments(43, &[]);
  github.assert_writes(&[], &[], "delivered again");
  let later = github.jobs(&[job("success", "2026-12-31T04:00:00Z")]);
  later.assert_writes(&[], &["POST issues/43/comments", "PATCH issues/43"], "a later success");
}

#[test]
fn a_response_that_is_not_as_documented_fails() {
  let broken_job = |key, value| GitHub::new("").jobs(&[with(job("failure", T2), key, value)]);
  let broken_issue = |key, value| GitHub::with_issue("failure", with(issue(42, "open", A, 9, T1), key, value), &[]);
  for key in ["name", "status", "conclusion", "completed_at"] {
    for value in [None, Some(Value::Null), Some(json!(1))] {
      broken_job(key, value).assert_fails(&["sync"], &[], &[], &format!("{key} が読めません"));
    }
  }
  for (key, value) in [("status", "done"), ("completed_at", "yesterday")] {
    broken_job(key, Some(json!(value))).assert_fails(&["sync"], &[], &[], &format!("{key} が読めません"));
  }
  for status in ["queued", "in_progress", "waiting", "requested", "pending"] {
    broken_job("status", Some(json!(status))).assert_writes(&[], &[], status);
  }
  for value in [json!(false), json!(1), json!("url"), json!([])] {
    broken_issue("pull_request", Some(value)).assert_fails(&["sync"], &[], &[], "pull_request が読めません");
  }
  let broken = [("number", json!(0), "番号が"), ("state", json!("OPEN"), "state が"), ("body", json!(1), "body が")];
  for (key, value, cause) in broken {
    for value in [None, Some(value)] {
      broken_issue(key, value).assert_fails(&["sync"], &[], &[], cause);
    }
  }
  let jobs = [("jobs", json!([{}])), ("jobs", json!([{"jobs": [null]}]))];
  let issues = [json!([{}]), json!([]), json!({}), json!([[null]])].map(|response| ("issues", response));
  for (file, response) in jobs.into_iter().chain(issues).chain([("comments-42", json!([[null]]))]) {
    for conclusion in ["failure", "success"] {
      let github = GitHub::with_issue(conclusion, issue(42, "open", B, 9, T1), &[]).put(file, &response);
      github.assert_fails(&["sync"], &[], &[], "の応答がオブジェクトの一覧ではありません");
    }
  }
  let broken = [(bot(), Value::Null, "番号が"), (bot(), json!(0), "番号が"), (json!({}), json!(1), "投稿者が")];
  for (user, number, cause) in broken {
    let response = json!({"user": user, "number": number});
    GitHub::new("failure").put("create", &response).assert_fails(&["sync"], &[], &["POST issues"], cause);
  }
}

#[test]
fn a_failed_call_stops_the_run() {
  let recovered = || GitHub::with_issue("success", issue(42, "open", B, 9, T1), &[]);
  let assert_stops = |github: GitHub, file: &str, writes: &[&str]| {
    // The stub still prints every page that it has, as `gh` does when a later page fails.
    fs::write(github.path(&format!("{file}.fail")), "").expect("write");
    github.assert_fails(&["sync"], &[], writes, "gh api repos/owner/name/");
  };
  for (file, writes) in [("jobs", 0), ("issues", 0), ("comments-42", 0), ("comment", 1), ("close", 2)] {
    assert_stops(recovered(), file, &[COMMENT, CLOSE][..writes]);
  }
  assert_stops(GitHub::new("failure"), "create", &["POST issues"]);
  let open = recovered().put("close", &json!({"state": "open"}));
  open.assert_fails(&["sync"], &[], &[COMMENT, CLOSE], "#42 が閉じていません");
}

#[test]
fn a_run_that_is_not_described_in_full_fails_before_any_call() {
  let keys = "GITHUB_REPOSITORY WORKFLOW_RUN_ID WORKFLOW_RUN_ATTEMPT WORKFLOW_NAME WORKFLOW_EVENT \
              WORKFLOW_HEAD_BRANCH WORKFLOW_HEAD_SHA WORKFLOW_RUN_URL";
  let invalid = [("WORKFLOW_RUN_ID", "0"), ("WORKFLOW_RUN_ATTEMPT", "0"), ("WORKFLOW_NAME", "C\nI")];
  let sha = [&A[1..], "gggggggggggggggggggggggggggggggggggggggg"].map(|sha| ("WORKFLOW_HEAD_SHA", sha));
  let github = GitHub::new("failure");
  for (key, value) in keys.split(' ').map(|key| (key, "")).chain(invalid).chain(sha) {
    github.assert_fails(&["sync"], &[(key, value)], &[], key);
    assert!(github.calls().is_empty(), "{key} {value:?}");
  }
}

#[test]
fn other_runs_and_dry_runs_change_nothing() {
  let github = GitHub::new("failure");
  for other in [("WORKFLOW_EVENT", "pull_request"), ("WORKFLOW_HEAD_BRANCH", "topic")] {
    github.assert_writes(&[other], &[], other.1);
    assert!(github.calls().is_empty(), "{other:?}");
  }
  let output = github.run(&["sync", "--dry-run"], &[]);
  assert!(output.status.success() && github.writes().is_empty(), "{}", stderr(&output));
  let summary = fs::read_to_string(github.path("summary")).expect("summary");
  assert!(summary.contains("dry-run") && summary.contains("- `Rust checks`（failure）: Issue を作成"), "{summary}");
}

#[test]
fn verify_opens_and_closes_an_issue_of_its_own() {
  let head = Command::new("git").args(["rev-parse", "HEAD"]).current_dir(repository()).output().expect("git");
  let head = String::from_utf8(head.stdout).expect("UTF-8");
  let assert_verifies = |github: &GitHub, variables: &[(&str, &str)], writes: &[&str]| {
    let output = github.run(&["verify"], variables);
    assert!(output.status.success(), "{}", stderr(&output));
    assert_eq!(github.writes(), writes);
  };
  let github = GitHub::new("failure");
  assert_verifies(&github, &[("VERIFY_HEAD_SHA", ""), ("VERIFY_COMPLETED_AT", T1)], &["POST issues"]);
  let body = github.body();
  assert!(body.contains(head.trim()) && body.contains(T1) && !body.contains("`CI`"), "{body}");

  let github = GitHub::new("");
  assert_verifies(&github, &[("VERIFY_CONCLUSION", "cancelled")], &[]);
  assert!(github.calls().iter().all(|call| !call.concat().contains("annotations")), "there is no job to read");

  // Without a time, the success completes now, which is after `T1`.
  let github = GitHub::with_issue("", json!({"number": 42, "state": "open", "user": bot(), "body": body}), &[]);
  assert_verifies(&github, &[("VERIFY_CONCLUSION", "success"), ("VERIFY_HEAD_SHA", head.trim())], &[COMMENT, CLOSE]);
}

#[test]
fn verify_rejects_an_input_that_could_be_read_in_another_way() {
  let long = "a".repeat(129);
  for (key, values) in [
    ("VERIFY_JOB_NAME", &["", " ", " a", "a ", "-a", "a\nb", "a`b", "a\u{7f}", &long][..]),
    ("VERIFY_HEAD_SHA", &["main", "-x", &A[1..], &A.replace('a', "g"), " "]),
    ("VERIFY_CONCLUSION", &["", "neutral", "Failure"]),
    ("VERIFY_COMPLETED_AT", &["now", "2026-12-31"]),
  ] {
    for value in values {
      GitHub::new("failure").assert_fails(&["verify"], &[(key, value)], &[], key);
    }
  }
  let github = GitHub::new("failure");
  assert!(github.run(&["verify"], &[("VERIFY_JOB_NAME", &long[1..])]).status.success(), "128 characters");
  for script in ["echo main", "exit 1"] {
    github.executable("git", &format!("#!/bin/sh\n{script}\n"));
    github.assert_fails(&["verify"], &[("VERIFY_HEAD_SHA", "")], &[], "git rev-parse HEAD");
  }
}

/// Checks what keeps the write permission away from code and input that `main` did not review.
fn check_workflow(yaml: &str) -> Result<(), String> {
  let words = yaml.lines().filter(|line| !line.trim_start().starts_with('#')).flat_map(str::split_whitespace);
  let flat = words.collect::<Vec<_>>().join(" ");
  for text in [
    "types: [completed] branches: [main] workflow_dispatch:",
    "permissions: {} jobs: sync: name: Sync main failure issues if: >- \
     ${{ (github.event_name == 'workflow_dispatch' && github.ref == 'refs/heads/main') \
     || (github.event_name == 'workflow_run' && github.event.workflow_run.head_branch == 'main' \
     && (github.event.workflow_run.event == 'push' || github.event.workflow_run.event == 'schedule')) }} \
     concurrency: group: >- ${{ github.event_name == 'workflow_dispatch' && 'main-failure-issue-verify' \
     || format('main-failure-issue-{0}', github.event.workflow.name) }} queue: max \
     runs-on: ubuntu-latest timeout-minutes: 10 permissions: actions: read checks: read contents: read issues: write \
     steps: - uses: actions/checkout@d23441a48e516b6c34aea4fa41551a30e30af803 # v6.1.0 \
     with: ref: main persist-credentials: false - name: Sync if: ${{ github.event_name == 'workflow_run' }} env: \
     GH_TOKEN: ${{ github.token }} GITHUB_REPOSITORY: ${{ github.repository }} \
     WORKFLOW_RUN_ID: ${{ github.event.workflow_run.id }} \
     WORKFLOW_RUN_ATTEMPT: ${{ github.event.workflow_run.run_attempt }} \
     WORKFLOW_NAME: ${{ github.event.workflow.name }} WORKFLOW_EVENT: ${{ github.event.workflow_run.event }} \
     WORKFLOW_HEAD_BRANCH: ${{ github.event.workflow_run.head_branch }} \
     WORKFLOW_HEAD_SHA: ${{ github.event.workflow_run.head_sha }} \
     WORKFLOW_RUN_URL: ${{ github.event.workflow_run.html_url }} \
     run: cargo xtask main-failure-issue sync - name: Verify if: ${{ github.event_name == 'workflow_dispatch' }} env:",
    "VERIFY_HEAD_SHA: ${{ inputs.verify_head_sha }} WORKFLOW_RUN_ID:",
  ] {
    if !flat.contains(text) {
      return Err(format!("missing: {text}"));
    }
  }
  let ends = flat.ends_with(" run: cargo xtask main-failure-issue verify") && flat.matches(" run: ").count() == 2;
  ends.then_some(()).ok_or_else(|| "unexpected step".to_owned())
}

#[test]
fn the_workflow_runs_only_reviewed_code_with_the_write_permission() {
  let yaml = fs::read_to_string(repository().join(".github/workflows/main-failure-issue.yml")).expect("workflow");
  check_workflow(&yaml).expect("the workflow of this repository");
  for (from, to) in [
    ("\npermissions: {}\n", "\n"),
    ("      issues: write", "      issues: write\n      contents: write"),
    ("      checks: read\n", ""),
    ("    branches: [main]\n", ""),
    (" && github.ref == 'refs/heads/main'", ""),
    ("&& github.event.workflow_run.head_branch == 'main'", ""),
    ("workflow_run.event == 'schedule'", "workflow_run.event == 'pull_request'"),
    ("d23441a48e516b6c34aea4fa41551a30e30af803", "v6"),
    ("          ref: main\n", "          ref: ${{ github.event.workflow_run.head_sha }}\n"),
    ("persist-credentials: false", "persist-credentials: true"),
    ("      queue: max\n", ""),
    ("      queue: max\n", "      queue: max\n      cancel-in-progress: true\n"),
    ("\njobs:", "\nconcurrency:\n  group: main-failure-issue\n\njobs:"),
    ("-{0}', github.event.workflow.name)", "-{0}', github.event.workflow_run.name)"),
    ("WORKFLOW_NAME: ${{ github.event.workflow.name }}", "WORKFLOW_NAME: ${{ github.event.workflow_run.name }}"),
    ("${{ inputs.verify_head_sha }}", "${{ inputs.verify_head_sha || github.sha }}"),
    ("main-failure-issue sync", "main-failure-issue sync ${{ github.event.workflow_run.id }}"),
  ] {
    assert!(yaml.contains(from), "{from}");
    assert!(check_workflow(&yaml.replacen(from, to, 1)).is_err(), "{from:?} -> {to:?}");
  }
}
