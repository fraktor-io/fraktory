//! Which issue a finished job creates, comments on, or closes.

use super::{IssueAction, JobConclusion, JobRun, RunTrigger, TrackedIssue};

/// Decides the change to GitHub issues for one finished job.
///
/// `issues` holds open and closed issues, so that a notification delivered again after the issue was closed does not
/// open another one.
#[must_use]
pub const fn decide(run: JobRun, issues: &[TrackedIssue]) -> IssueAction {
  match run.trigger {
    | RunTrigger::Other => IssueAction::NoOp,
    | RunTrigger::MainPush | RunTrigger::Schedule => match run.conclusion {
      | JobConclusion::Failure | JobConclusion::TimedOut => report_failure(issues),
      | JobConclusion::Success => close_recovered(issues),
      | JobConclusion::Skipped | JobConclusion::Cancelled => IssueAction::NoOp,
    },
  }
}

const fn report_failure(issues: &[TrackedIssue]) -> IssueAction {
  let mut action = IssueAction::CreateIssue;
  let mut index = 0;
  while index < issues.len() {
    let issue = issues[index];
    if issue.tracks_job() {
      if issue.records_run {
        return IssueAction::NoOp;
      }
      if issue.open {
        action = IssueAction::CommentExisting(issue.number);
      }
    }
    index += 1;
  }
  action
}

const fn close_recovered(issues: &[TrackedIssue]) -> IssueAction {
  let mut index = 0;
  while index < issues.len() {
    let issue = issues[index];
    if issue.tracks_job() && issue.open && issue.commit_order.recovers() {
      return IssueAction::CloseIssue(issue.number);
    }
    index += 1;
  }
  IssueAction::NoOp
}
