//! Which issue a finished job creates, comments on, or closes.

use super::{all_failures_recovered, IssueAction, JobConclusion, JobRun, RunTrigger, TrackedIssue};

/// Decides the change to GitHub issues for one finished job.
///
/// `issues` holds open and closed issues, so that a notification delivered again after the issue was closed does not
/// open another one. A success closes nothing when a job of the same name failed in the same attempt, because only
/// the name identifies a job, and the order in which GitHub lists the two does not show which result is newer.
#[must_use]
pub fn decide(run: JobRun, issues: &[TrackedIssue]) -> IssueAction {
  match run.trigger {
    | RunTrigger::Other => IssueAction::NoOp,
    | RunTrigger::MainPush | RunTrigger::Schedule => match run.conclusion {
      | JobConclusion::Failure | JobConclusion::TimedOut => report_failure(issues),
      | JobConclusion::Success => {
        if run.same_attempt_failed {
          IssueAction::NoOp
        } else {
          close_recovered(issues)
        }
      },
      | JobConclusion::Skipped | JobConclusion::Cancelled => IssueAction::NoOp,
    },
  }
}

const fn report_failure(issues: &[TrackedIssue]) -> IssueAction {
  let mut action = IssueAction::CreateIssue;
  let mut index = 0;
  while index < issues.len() {
    let issue = &issues[index];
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

fn close_recovered(issues: &[TrackedIssue]) -> IssueAction {
  let mut index = 0;
  while index < issues.len() {
    let issue = &issues[index];
    if issue.tracks_job() && issue.open && all_failures_recovered(&issue.failures) {
      return IssueAction::CloseIssue(issue.number);
    }
    index += 1;
  }
  IssueAction::NoOp
}
