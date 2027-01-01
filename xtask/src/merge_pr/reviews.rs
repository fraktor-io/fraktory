//! Reads what `gh` prints about the reviews of Codex and CodeRabbit into the observations of the decision.
//!
//! Every text holds one JSON object per line, as the `--jq` filters in this file write them. A text that cannot be
//! read never counts as a finished review or as a started wait.

use std::time::{SystemTime, UNIX_EPOCH};

use fraktory_tool_decision::merge_pr::{
  checks::{CheckRunConclusion, CheckRunStatus},
  CodeRabbitCheck, CodexReview,
};
use serde_json::Value;

use super::parse_commit_id;

// 公開リポジトリでは誰でもコメントとチェックの名前をまねられるので、投稿者のログインとアプリの slug で見分ける。
const CODEX_LOGIN: &str = "chatgpt-codex-connector[bot]";
const CODE_RABBIT_APP: &str = "coderabbitai";
const CI_APP: &str = "github-actions";

const CODEX_STATE_START: &str = "<!-- codex-review-state:v1 ";
const CODEX_STATE_END: &str = " -->";

pub(super) const COMMENTS_JQ: &str = ".[] | {login: .user.login, body}";
pub(super) const CHECK_RUNS_JQ: &str = ".check_runs[] | {id, app: .app.slug, status, conclusion, \
   title: .output.title, started: (.started_at | if . == null then null else fromdateiso8601 end)}";
// Draft のまま Ready にした記録が無ければ、開いたときから Ready である。Draft に戻っていれば、Ready ではない。
pub(super) const READY_QUERY: &str = "
  query($owner: String!, $name: String!, $number: Int!) {
    repository(owner: $owner, name: $name) {
      pullRequest(number: $number) {
        createdAt
        isDraft
        timelineItems(last: 1, itemTypes: [READY_FOR_REVIEW_EVENT]) {
          nodes { ... on ReadyForReviewEvent { createdAt } }
        }
      }
    }
  }";
pub(super) const READY_JQ: &str = ".data.repository.pullRequest | if .isDraft then null \
   else (.timelineItems.nodes[0].createdAt // .createdAt) | fromdateiso8601 end";

/// The check runs of the head that the decision needs.
#[derive(Default)]
pub(super) struct CheckRuns {
  /// The latest check run of CodeRabbit.
  pub(super) code_rabbit: Option<CodeRabbitRun>,
  /// The seconds since the first CI check run started.
  pub(super) first_ci_elapsed_secs: Option<u64>,
}

/// The check run of CodeRabbit, with the words of GitHub for the messages.
pub(super) struct CodeRabbitRun {
  pub(super) check: CodeRabbitCheck,
  status: String,
  conclusion: Option<String>,
  title: Option<String>,
}

impl CodeRabbitRun {
  /// The conclusion (or the status, without one) and the title, as GitHub words them.
  pub(super) fn describe(&self) -> String {
    let state = match &self.conclusion {
      | Some(conclusion) => format!("conclusion は `{conclusion}`"),
      | None => format!("conclusion はまだ無く、status は `{}`", self.status),
    };
    match &self.title {
      | Some(title) => format!("{state}、見出しは「{title}」"),
      | None => format!("{state}、見出しは無い"),
    }
  }
}

pub(super) fn now_secs() -> u64 {
  SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |elapsed| elapsed.as_secs())
}

/// The seconds from a time that `gh` printed as epoch seconds. `None` when it printed no time.
pub(super) fn elapsed_secs(started: &str, now: u64) -> Option<u64> {
  started.trim().parse::<u64>().ok().map(|started| now.saturating_sub(started))
}

fn json_lines(text: &str) -> Option<Vec<Value>> {
  text.lines().map(|line| serde_json::from_str(line).ok()).collect()
}

fn text_of(value: &Value, key: &str) -> Option<String> {
  value[key].as_str().map(str::to_owned)
}

/// The code review that the latest state comment of Codex reports, from the comments that [`COMMENTS_JQ`] printed.
pub(super) fn codex_review(comments: &str) -> CodexReview {
  let Some(comments) = json_lines(comments) else {
    return CodexReview::Unreadable;
  };
  let state = comments
    .iter()
    .filter(|comment| comment["login"] == CODEX_LOGIN)
    .filter_map(|comment| comment["body"].as_str()?.split_once(CODEX_STATE_START))
    .next_back();
  let Some((_, state)) = state else {
    return CodexReview::Absent;
  };
  let Some(state) = state.split_once(CODEX_STATE_END).and_then(|(json, _)| serde_json::from_str::<Value>(json).ok())
  else {
    return CodexReview::Unreadable;
  };
  let review = &state["code_review"];
  if review["status"] != "completed" {
    return CodexReview::NotFinished;
  }
  match review["commit_sha"].as_str().and_then(parse_commit_id) {
    | Some(commit) => CodexReview::Completed { commit },
    | None => CodexReview::Unreadable,
  }
}

/// Whether `login` already posted a comment that starts with the marker. `None` when the comments cannot be read.
pub(super) fn has_comment(comments: &str, login: &str, marker: &str) -> Option<bool> {
  let comments = json_lines(comments)?;
  Some(
    comments.iter().any(|comment| {
      comment["login"] == login && comment["body"].as_str().is_some_and(|body| body.starts_with(marker))
    }),
  )
}

/// Reads the check runs that [`CHECK_RUNS_JQ`] printed. A text that cannot be read has no check run.
pub(super) fn check_runs(text: &str, now: u64) -> CheckRuns {
  let runs = json_lines(text).unwrap_or_default();
  let started_by = |app: &'static str| {
    runs.iter().filter(move |run| run["app"] == app).map(|run| (run["started"].as_u64(), run["id"].as_u64(), run))
  };
  let elapsed = |started: u64| now.saturating_sub(started);
  // まだ始まっていないチェックは、いちばん新しいものとして、経過 0 秒に数える。
  let code_rabbit = started_by(CODE_RABBIT_APP)
    .map(|(started, id, run)| (started.unwrap_or(now), id, run))
    .max_by_key(|(started, id, _)| (*started, *id))
    .map(|(started, _, run)| CodeRabbitRun {
      check: CodeRabbitCheck {
        status: match run["status"].as_str() {
          | Some("completed") => CheckRunStatus::Completed,
          | _ => CheckRunStatus::Other,
        },
        conclusion: match run["conclusion"].as_str() {
          | Some("success") => CheckRunConclusion::Success,
          | Some("neutral") => CheckRunConclusion::Neutral,
          | Some("skipped") => CheckRunConclusion::Skipped,
          | _ => CheckRunConclusion::Other,
        },
        elapsed_secs: elapsed(started),
      },
      status: text_of(run, "status").unwrap_or_default(),
      conclusion: text_of(run, "conclusion"),
      title: text_of(run, "title"),
    });
  let first_ci_elapsed_secs = started_by(CI_APP).filter_map(|(started, ..)| started).min().map(elapsed);
  CheckRuns { code_rabbit, first_ci_elapsed_secs }
}
