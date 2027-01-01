//! The GitHub API through `gh`. A failed call or a response that is not as documented is an error.

use fraktory_tool_decision::workflow::main_failure_issue::{CommitOrder, JobConclusion};
use serde_json::Value;

use super::{
  marker::{is_name, parse_event_marker, parse_issue_marker, positive, EventKind, Record},
  timestamp::Timestamp,
};
use crate::command;

/// `github-actions[bot]`, the author of everything that a workflow writes with its own token.
const BOT_LOGIN: &str = "github-actions[bot]";
const BOT_ID: u64 = 41_898_282;

/// A repository, as `<owner>/<name>`.
pub(super) struct Repository(pub(super) String);

/// One finished job of a workflow run.
pub(super) struct Job {
  pub(super) name: String,
  pub(super) conclusion: JobConclusion,
  /// The conclusion as GitHub writes it, or `timed_out` for a cancelled job that ran out of time.
  pub(super) label: String,
  /// GitHub reports the job as cancelled, and nothing shows why. Its conclusion is then `TimedOut`.
  pub(super) unclear_cancellation: bool,
  pub(super) completed_at: Timestamp,
  pub(super) url: String,
}

/// An issue, open or closed.
pub(super) struct Issue {
  pub(super) number: u64,
  pub(super) open: bool,
  /// The failure that the issue was opened for. `None` when automation does not own the issue.
  pub(super) opened_for: Option<Record>,
}

impl Repository {
  /// The finished jobs of one attempt, where a cancelled job that ran out of time is a timed out one. Jobs without a
  /// page of their own link to `run_url`.
  pub(super) fn jobs(&self, run_id: u64, run_attempt: u64, run_url: &str) -> Result<Vec<Job>, String> {
    let path = format!("actions/runs/{run_id}/attempts/{run_attempt}/jobs?per_page=100");
    let jobs = self.list(&path, |page| page.get("jobs")?.as_array())?;
    let parse = |entry| match parse_job(entry, run_url)? {
      | Some(job) if job.conclusion == JobConclusion::Cancelled => self.classify_cancelled(job, entry).map(Some),
      | job => Ok(job),
    };
    jobs.iter().filter_map(|entry| parse(entry).transpose()).collect()
  }

  /// Tells a job that ran out of time from one that was cancelled, by the annotations of that job.
  fn classify_cancelled(&self, job: Job, entry: &Value) -> Result<Job, String> {
    let unreadable = |key| format!("ジョブ `{}` の {key} が読めません: {}", job.name, entry[key]);
    let id = positive(entry.get("id")).ok_or_else(|| unreadable("id"))?;
    let steps = entry["steps"].as_array().ok_or_else(|| unreadable("steps"))?;
    let annotations = self.list(&format!("check-runs/{id}/annotations?per_page=100"), Value::as_array)?;
    let failures = failure_messages(&annotations).map_err(|error| format!("ジョブ `{}` の注釈: {error}", job.name))?;
    Ok(match parse_cancellation(&failures, !steps.is_empty()) {
      | Some(JobConclusion::TimedOut) => {
        Job { conclusion: JobConclusion::TimedOut, label: "timed_out".to_owned(), ..job }
      },
      | Some(conclusion) => Job { conclusion, ..job },
      | None => Job { conclusion: JobConclusion::TimedOut, unclear_cancellation: true, ..job },
    })
  }

  /// The issues that automation may own, open and closed, in the order of their numbers.
  pub(super) fn issues(&self) -> Result<Vec<Issue>, String> {
    let entries = self.list("issues?state=all&creator=github-actions%5Bbot%5D&per_page=100", Value::as_array)?;
    let mut issues = entries.iter().filter_map(|e| parse_issue(e).transpose()).collect::<Result<Vec<_>, _>>()?;
    issues.sort_by_key(|issue| issue.number);
    issues.dedup_by_key(|issue| issue.number);
    Ok(issues)
  }

  /// The executions of the job of `opened_for` that trusted comments record.
  pub(super) fn events(&self, number: u64, opened_for: &Record) -> Result<Vec<(EventKind, Record)>, String> {
    let comments = self.list(&format!("issues/{number}/comments?per_page=100"), Value::as_array)?;
    let bodies = comments.iter().filter(|comment| is_trusted(comment)).map(body).collect::<Result<Vec<_>, _>>()?;
    Ok(bodies.into_iter().filter_map(parse_event_marker).filter(|(_, record)| record.is_same_job(opened_for)).collect())
  }

  /// Where `head` stands relative to `base`.
  pub(super) fn compare(&self, base: &str, head: &str) -> Result<CommitOrder, String> {
    let response = api(&[], &format!("repos/{}/compare/{base}...{head}", self.0))?;
    match response["status"].as_str() {
      | Some("identical") => Ok(CommitOrder::Same),
      | Some("ahead") => Ok(CommitOrder::Newer),
      | Some("behind") => Ok(CommitOrder::Older),
      | Some("diverged") => Ok(CommitOrder::Diverged),
      | status => Err(format!("{base} と {head} の比較の status が読めません: {status:?}")),
    }
  }

  pub(super) fn create_issue(&self, title: &str, body: &str) -> Result<u64, String> {
    let (title, body) = (format!("title={title}"), format!("body={body}"));
    let created = self.post("issues", &["-f", &title, "-f", &body, "-f", "labels[]=bug"])?;
    positive(created.get("number")).ok_or_else(|| "作成した Issue の番号が読めません".to_owned())
  }

  pub(super) fn comment(&self, number: u64, body: &str) -> Result<(), String> {
    self.post(&format!("issues/{number}/comments"), &["-f", &format!("body={body}")]).map(|_| ())
  }

  pub(super) fn close(&self, number: u64) -> Result<(), String> {
    let fields = ["--method", "PATCH", "-f", "state=closed", "-f", "state_reason=completed"];
    let closed = api(&fields, &format!("repos/{}/issues/{number}", self.0))?;
    (closed["state"] == "closed").then_some(()).ok_or_else(|| format!("#{number} が閉じていません"))
  }

  /// Posts as the bot. Anything that another account writes would not be trusted on the next run, and be posted again.
  fn post(&self, path: &str, fields: &[&str]) -> Result<Value, String> {
    let response = api(&[&["--method", "POST"], fields].concat(), &format!("repos/{}/{path}", self.0))?;
    let is_bot = is_trusted(&response);
    is_bot.then_some(response).ok_or_else(|| format!("{path} への投稿者が {BOT_LOGIN} ではありません"))
  }

  /// The entries of every page, where `entries` finds the array of one page.
  fn list(&self, path: &str, entries: fn(&Value) -> Option<&Vec<Value>>) -> Result<Vec<Value>, String> {
    let response = api(&["--paginate", "--slurp"], &format!("repos/{}/{path}", self.0))?;
    let pages = response.as_array().filter(|pages| !pages.is_empty());
    let lists = pages.and_then(|pages| pages.iter().map(entries).collect::<Option<Vec<_>>>());
    let entries = lists.map(|lists| lists.into_iter().flatten().cloned().collect::<Vec<_>>());
    let objects = entries.filter(|entries| entries.iter().all(Value::is_object));
    objects.ok_or_else(|| format!("{path} の応答がオブジェクトの一覧ではありません"))
  }
}

fn api(options: &[&str], endpoint: &str) -> Result<Value, String> {
  let output = command::separate("gh", &[&["api"], options, &[endpoint]].concat());
  if !output.success {
    return Err(format!("gh api {endpoint}: {}", output.error));
  }
  serde_json::from_str(&output.text).map_err(|error| format!("gh api {endpoint} の応答が JSON ではありません: {error}"))
}

fn is_trusted(entry: &Value) -> bool {
  let user = &entry["user"];
  user["login"] == BOT_LOGIN && user["id"] == BOT_ID && user["type"] == "Bot"
}

fn body(entry: &Value) -> Result<&str, String> {
  match entry.get("body") {
    | Some(Value::String(body)) => Ok(body),
    | Some(Value::Null) => Ok(""),
    | _ => Err("Issue かコメントの body が読めません".to_owned()),
  }
}

/// `None` for a pull request, which GitHub lists among the issues.
fn parse_issue(entry: &Value) -> Result<Option<Issue>, String> {
  let number = positive(entry.get("number")).ok_or("Issue の番号が読めません")?;
  match &entry["pull_request"] {
    | Value::Null => {},
    | Value::Object(_) => return Ok(None),
    | other => return Err(format!("#{number} の pull_request が読めません: {other}")),
  }
  let open = match entry["state"].as_str() {
    | Some("open") => true,
    | Some("closed") => false,
    | state => return Err(format!("#{number} の state が読めません: {state:?}")),
  };
  let opened_for = if is_trusted(entry) { parse_issue_marker(body(entry)?) } else { None };
  Ok(Some(Issue { number, open, opened_for }))
}

/// `None` for a job that has not finished.
fn parse_job(entry: &Value, run_url: &str) -> Result<Option<Job>, String> {
  let name = entry["name"].as_str().filter(|name| is_name(name)).ok_or("ジョブの name が読めません")?;
  let unreadable = |key| format!("ジョブ `{name}` の {key} が読めません: {}", entry[key]);
  match entry["status"].as_str() {
    | Some("completed") => {},
    | Some("queued" | "in_progress" | "waiting" | "requested" | "pending") => return Ok(None),
    | _ => return Err(unreadable("status")),
  }
  let label = entry["conclusion"].as_str().ok_or_else(|| unreadable("conclusion"))?;
  let conclusion =
    parse_conclusion(label).ok_or_else(|| format!("ジョブ `{name}` の conclusion を知りません: {label:?}"))?;
  let completed_at = entry["completed_at"].as_str().and_then(Timestamp::parse);
  let completed_at = completed_at.ok_or_else(|| unreadable("completed_at"))?;
  let url = entry["html_url"].as_str().unwrap_or(run_url).to_owned();
  let (name, label) = (name.to_owned(), label.to_owned());
  Ok(Some(Job { name, conclusion, label, unclear_cancellation: false, completed_at, url }))
}

/// Maps the conclusion of a job on GitHub.
///
/// A job that could not start or that waits for a person did not do its work, so it counts as a failure. A neutral job
/// shows neither a failure nor a recovery, as a skipped one. Any other value, `stale` included, is unknown.
pub(super) fn parse_conclusion(label: &str) -> Option<JobConclusion> {
  match label {
    | "failure" | "action_required" | "startup_failure" => Some(JobConclusion::Failure),
    | "timed_out" => Some(JobConclusion::TimedOut),
    | "success" => Some(JobConclusion::Success),
    | "skipped" | "neutral" => Some(JobConclusion::Skipped),
    | "cancelled" => Some(JobConclusion::Cancelled),
    | _ => None,
  }
}

/// Why GitHub reports a job as `cancelled`, which it also does for one that exceeds `timeout-minutes`. `None` when
/// neither the messages of its failure annotations nor its steps show the reason.
///
/// "The operation was canceled." shows nothing, because GitHub adds it in both cases.
fn parse_cancellation(failures: &[&str], has_steps: bool) -> Option<JobConclusion> {
  let any = |text| failures.iter().any(|message| message.contains(text));
  if any("has exceeded the maximum execution time of") {
    return Some(JobConclusion::TimedOut);
  }
  let is_cancelled = any("Canceling since a higher priority waiting request for ") || any("The run was canceled by @");
  (is_cancelled || !has_steps).then_some(JobConclusion::Cancelled)
}

/// The messages of the annotations with the level `failure`.
fn failure_messages(annotations: &[Value]) -> Result<Vec<&str>, String> {
  let mut messages = Vec::new();
  for annotation in annotations {
    let text = |key| annotation[key].as_str().ok_or_else(|| format!("{key} が読めません: {}", annotation[key]));
    let (level, message) = (text("annotation_level")?, text("message")?);
    if level == "failure" {
      messages.push(message);
    }
  }
  Ok(messages)
}
