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
  /// The conclusion as GitHub writes it.
  pub(super) label: String,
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
  /// The finished jobs of one attempt. Jobs without a page of their own link to `run_url`.
  pub(super) fn jobs(&self, run_id: u64, run_attempt: u64, run_url: &str) -> Result<Vec<Job>, String> {
    let path = format!("actions/runs/{run_id}/attempts/{run_attempt}/jobs?per_page=100");
    let jobs = self.list(&path, |page| page.get("jobs")?.as_array())?;
    jobs.iter().filter_map(|job| parse_job(job, run_url).transpose()).collect()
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
  Ok(Some(Job { name: name.to_owned(), conclusion, label: label.to_owned(), completed_at, url }))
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
