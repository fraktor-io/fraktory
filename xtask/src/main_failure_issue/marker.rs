//! The marker on the first line of an issue or a comment, which records one execution of a job.
//!
//! Only the text is judged here. Whether the author may be trusted is checked where the response of GitHub is read.

use serde_json::{json, Map, Value};

use super::timestamp::Timestamp;

const ISSUE_PREFIX: &str = "<!-- fraktory:main-failure-issue ";
const EVENT_PREFIX: &str = "<!-- fraktory:main-failure-issue-event ";
const SUFFIX: &str = " -->";

/// One finished execution of a job.
#[derive(Debug, Clone)]
pub(super) struct Record {
  pub(super) workflow: String,
  pub(super) job: String,
  /// The full commit hash, in lower case.
  pub(super) sha: String,
  pub(super) run_id: u64,
  /// Only shown. A partial rerun reports the jobs that it did not run again under a new attempt.
  pub(super) run_attempt: u64,
  pub(super) completed_at: Timestamp,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EventKind {
  Failure,
  Recovery,
}

impl EventKind {
  const fn name(self) -> &'static str {
    match self {
      | Self::Failure => "failure",
      | Self::Recovery => "recovery",
    }
  }
}

impl Record {
  pub(super) fn is_same_job(&self, other: &Self) -> bool {
    self.workflow == other.workflow && self.job == other.job
  }

  pub(super) fn is_same_execution(&self, other: &Self) -> bool {
    self.run_id == other.run_id && self.completed_at == other.completed_at
  }

  /// The marker of a comment of the given kind, or of an issue for `None`.
  pub(super) fn marker(&self, kind: Option<EventKind>) -> String {
    let mut fields = json!({"v": 1, "workflow": self.workflow, "job": self.job, "sha": self.sha, "run_id": self.run_id,
      "run_attempt": self.run_attempt, "completed_at": self.completed_at.to_string()});
    if let Some(kind) = kind {
      fields["kind"] = kind.name().into();
    }
    let prefix = if kind.is_some() { EVENT_PREFIX } else { ISSUE_PREFIX };
    // Without a `>`, no value can end the HTML comment.
    format!("{prefix}{}{SUFFIX}", fields.to_string().replace('>', "\\u003e"))
  }

  /// Reads the fields of a marker, which must have exactly `count` keys.
  fn from_fields(fields: &Map<String, Value>, count: usize) -> Option<Self> {
    if fields.len() != count || fields.get("v")?.as_u64() != Some(1) {
      return None;
    }
    let text = |key| fields.get(key).and_then(Value::as_str);
    Some(Self {
      workflow: text("workflow").filter(|name| is_name(name))?.to_owned(),
      job: text("job").filter(|name| is_name(name))?.to_owned(),
      sha: parse_sha(text("sha")?)?,
      run_id: positive(fields.get("run_id"))?,
      run_attempt: positive(fields.get("run_attempt"))?,
      completed_at: Timestamp::parse(text("completed_at")?)?,
    })
  }
}

pub(super) fn parse_issue_marker(body: &str) -> Option<Record> {
  Record::from_fields(&payload(body, ISSUE_PREFIX)?, 7)
}

pub(super) fn parse_event_marker(body: &str) -> Option<(EventKind, Record)> {
  let fields = payload(body, EVENT_PREFIX)?;
  let name = fields.get("kind")?.as_str()?;
  let kind = [EventKind::Failure, EventKind::Recovery].into_iter().find(|kind| kind.name() == name)?;
  Some((kind, Record::from_fields(&fields, 8)?))
}

/// Whether the text names a workflow or a job: not blank, and on one line.
pub(super) fn is_name(text: &str) -> bool {
  !text.trim().is_empty() && !text.contains(char::is_control)
}

pub(super) fn parse_sha(text: &str) -> Option<String> {
  (text.len() == 40 && text.bytes().all(|byte| byte.is_ascii_hexdigit())).then(|| text.to_ascii_lowercase())
}

pub(super) fn positive(value: Option<&Value>) -> Option<u64> {
  value?.as_u64().filter(|number| *number > 0)
}

fn payload(body: &str, prefix: &str) -> Option<Map<String, Value>> {
  let line = body.split('\n').next()?;
  let json = line.strip_suffix('\r').unwrap_or(line).strip_prefix(prefix)?.strip_suffix(SUFFIX)?;
  if json.contains('>') {
    return None;
  }
  // The map keeps one value of a repeated key, so it then has fewer keys than the text.
  serde_json::from_str(json).ok().filter(|fields: &Map<_, _>| fields.len() == count_keys(json))
}

/// How many keys the text of a JSON object has, which is how many colons are outside its strings.
fn count_keys(json: &str) -> usize {
  let without_escapes = json.replace(r"\\", "").replace(r#"\""#, "");
  without_escapes.split('"').step_by(2).map(|outside| outside.matches(':').count()).sum()
}
