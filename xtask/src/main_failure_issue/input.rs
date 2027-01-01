//! The run to handle, from the environment variables that `main-failure-issue.yml` sets.

use std::env;

use fraktory_tool_decision::workflow::main_failure_issue::RunTrigger;

use super::{
  github::{parse_conclusion, Job, Repository},
  marker::{is_name, parse_sha},
  timestamp::Timestamp,
};
use crate::{command, quint_lean::repository_root};

/// The workflow that `verify` reports for. No workflow file has this name, so its issues never mix with real ones.
const VERIFY_WORKFLOW: &str = "Main failure issue verification";

/// One attempt of a workflow run.
pub(super) struct Run {
  pub(super) repository: Repository,
  pub(super) id: u64,
  pub(super) attempt: u64,
  pub(super) url: String,
  pub(super) workflow: String,
  pub(super) sha: String,
  pub(super) trigger: RunTrigger,
}

/// The run that `workflow_run` reports.
pub(super) fn completed_run() -> Result<Run, String> {
  let (event, branch) = (required("WORKFLOW_EVENT")?, required("WORKFLOW_HEAD_BRANCH")?);
  let trigger = match (branch.as_str(), event.as_str()) {
    | ("main", "push") => RunTrigger::MainPush,
    | ("main", "schedule") => RunTrigger::Schedule,
    | _ => RunTrigger::Other,
  };
  run(required("WORKFLOW_NAME")?, sha("WORKFLOW_HEAD_SHA", &required("WORKFLOW_HEAD_SHA")?)?, trigger)
}

/// The made-up run and job of a manual verification.
pub(super) fn verification() -> Result<(Run, Job), String> {
  let name = required("VERIFY_JOB_NAME")?;
  if name.chars().count() > 128 || name.trim() != name || name.starts_with('-') || name.contains('`') {
    return Err(format!("VERIFY_JOB_NAME が長いか、前後の空白、先頭の `-`、バッククォートがあります: {name:?}"));
  }
  let label = required("VERIFY_CONCLUSION")?;
  let conclusion = parse_conclusion(&label)
    .filter(|_| ["failure", "timed_out", "success", "skipped", "cancelled"].contains(&label.as_str()))
    .ok_or_else(|| format!("VERIFY_CONCLUSION の値を知りません: {label:?}"))?;
  let completed_at = optional("VERIFY_COMPLETED_AT")?.map_or_else(Timestamp::now, |text| {
    Timestamp::parse(&text).ok_or_else(|| format!("VERIFY_COMPLETED_AT が RFC 3339 の時刻ではありません: {text:?}"))
  })?;
  let sha = optional("VERIFY_HEAD_SHA")?.map_or_else(checked_out_commit, |text| sha("VERIFY_HEAD_SHA", &text))?;
  let run = run(VERIFY_WORKFLOW.to_owned(), sha, RunTrigger::MainPush)?;
  let url = run.url.clone();
  Ok((run, Job { name, conclusion, label, unclear_cancellation: false, completed_at, url }))
}

fn run(workflow: String, sha: String, trigger: RunTrigger) -> Result<Run, String> {
  Ok(Run {
    repository: Repository(required("GITHUB_REPOSITORY")?),
    id: positive("WORKFLOW_RUN_ID")?,
    attempt: positive("WORKFLOW_RUN_ATTEMPT")?,
    url: required("WORKFLOW_RUN_URL")?,
    workflow,
    sha,
    trigger,
  })
}

fn checked_out_commit() -> Result<String, String> {
  let output = command::separate("git", &["-C", &repository_root()?.to_string_lossy(), "rev-parse", "HEAD"]);
  if !output.success {
    return Err(format!("git rev-parse HEAD: {}", output.error));
  }
  sha("git rev-parse HEAD", &output.text)
}

/// The variable, or `None` when it is unset or empty. GitHub passes an input that was left out as an empty text.
fn optional(key: &str) -> Result<Option<String>, String> {
  match env::var(key) {
    | Ok(value) if value.is_empty() => Ok(None),
    | Ok(value) if is_name(&value) => Ok(Some(value)),
    | Ok(value) => Err(format!("{key} が空白だけか、制御文字を含みます: {value:?}")),
    | Err(env::VarError::NotPresent) => Ok(None),
    | Err(error) => Err(format!("{key}: {error}")),
  }
}

fn required(key: &str) -> Result<String, String> {
  optional(key)?.ok_or_else(|| format!("環境変数 {key} がありません"))
}

fn positive(key: &str) -> Result<u64, String> {
  let text = required(key)?;
  text.parse().ok().filter(|number| *number > 0).ok_or_else(|| format!("{key} が正の整数ではありません: {text:?}"))
}

fn sha(source: &str, text: &str) -> Result<String, String> {
  parse_sha(text).ok_or_else(|| format!("{source} が 40 桁の 16 進数ではありません: {text:?}"))
}
