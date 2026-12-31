//! Example and property tests for `fraktory_tool_decision::workflow::main_failure_issue`.

use fraktory_tool_decision::workflow::main_failure_issue::{
  decide, validate_workflow_registry, CommitOrder, IssueAction, JobConclusion, JobRun, RegistryFault, RunTrigger,
  TrackedIssue, WorkflowListing,
};
use proptest::{bool::ANY, collection::vec, prelude::*, sample::select};

const PUSH_FAILED: JobRun = JobRun { trigger: RunTrigger::MainPush, conclusion: JobConclusion::Failure };
const PUSH_SUCCEEDED: JobRun = JobRun { trigger: RunTrigger::MainPush, conclusion: JobConclusion::Success };
const OPEN: TrackedIssue = TrackedIssue {
  number: 182,
  open: true,
  automated: true,
  same_job: true,
  records_run: false,
  commit_order: CommitOrder::Newer,
};
const MONITORED: WorkflowListing = WorkflowListing { monitored: 1, ignored: 0, has_reason: false };
const IGNORED: WorkflowListing = WorkflowListing { monitored: 0, ignored: 1, has_reason: true };

#[test]
fn a_failure_creates_one_issue_and_then_comments_on_it() {
  for trigger in [RunTrigger::MainPush, RunTrigger::Schedule] {
    for conclusion in [JobConclusion::Failure, JobConclusion::TimedOut] {
      let run = JobRun { trigger, conclusion };
      assert_eq!(decide(run, &[]), IssueAction::CreateIssue);
      assert_eq!(decide(run, &[OPEN]), IssueAction::CommentExisting(182));
    }
  }
}

#[test]
fn a_failure_ignores_issues_of_people_other_jobs_and_closed_ones() {
  let issues = [
    TrackedIssue { automated: false, records_run: true, ..OPEN },
    TrackedIssue { same_job: false, records_run: true, ..OPEN },
    TrackedIssue { open: false, ..OPEN },
  ];
  assert_eq!(decide(PUSH_FAILED, &issues), IssueAction::CreateIssue);
}

#[test]
fn a_notification_delivered_twice_changes_nothing_even_after_the_issue_was_closed() {
  for open in [true, false] {
    let recorded = TrackedIssue { open, records_run: true, ..OPEN };
    assert_eq!(decide(PUSH_FAILED, &[recorded]), IssueAction::NoOp);
    assert_eq!(decide(PUSH_FAILED, &[OPEN, recorded]), IssueAction::NoOp);
  }
}

#[test]
fn a_success_closes_only_at_the_failed_commit_or_a_newer_one() {
  let at = |commit_order| decide(PUSH_SUCCEEDED, &[TrackedIssue { commit_order, ..OPEN }]);
  assert_eq!(at(CommitOrder::Same), IssueAction::CloseIssue(182));
  assert_eq!(at(CommitOrder::Newer), IssueAction::CloseIssue(182));
  assert_eq!(at(CommitOrder::Older), IssueAction::NoOp);
  assert_eq!(at(CommitOrder::Diverged), IssueAction::NoOp);
  assert_eq!(decide(PUSH_SUCCEEDED, &[]), IssueAction::NoOp);
}

#[test]
fn the_registry_rejects_the_first_fault() {
  let missing = WorkflowListing { has_reason: false, ..IGNORED };
  let absent = WorkflowListing { monitored: 0, ..MONITORED };
  assert_eq!(validate_workflow_registry(&[MONITORED, IGNORED]), Ok(()));
  assert_eq!(validate_workflow_registry(&[MONITORED, absent, missing]), Err(RegistryFault::Unclassified(1)));
  assert_eq!(validate_workflow_registry(&[IGNORED, missing, absent]), Err(RegistryFault::MissingReason(1)));
  for (monitored, ignored) in [(1, 1), (2, 0), (0, 2), (usize::MAX, usize::MAX)] {
    let twice = WorkflowListing { monitored, ignored, has_reason: true };
    assert_eq!(validate_workflow_registry(&[twice]), Err(RegistryFault::Duplicated(0)));
  }
}

prop_compose! {
  fn any_issue()(
    number: u64,
    open in ANY,
    automated in ANY,
    same_job in ANY,
    records_run in ANY,
    commit_order in select(vec![CommitOrder::Older, CommitOrder::Same, CommitOrder::Newer, CommitOrder::Diverged]),
  ) -> TrackedIssue {
    TrackedIssue { number, open, automated, same_job, records_run, commit_order }
  }
}

prop_compose! {
  fn any_run()(
    trigger in select(vec![RunTrigger::MainPush, RunTrigger::Schedule, RunTrigger::Other]),
    conclusion in select(vec![
      JobConclusion::Failure,
      JobConclusion::TimedOut,
      JobConclusion::Success,
      JobConclusion::Skipped,
      JobConclusion::Cancelled,
    ]),
  ) -> JobRun {
    JobRun { trigger, conclusion }
  }
}

proptest! {
  #[test]
  fn issues_of_people_and_other_jobs_never_change_the_action(run in any_run(), issues in vec(any_issue(), 0..12)) {
    let own: Vec<_> = issues.iter().copied().filter(|issue| issue.automated && issue.same_job).collect();
    prop_assert_eq!(decide(run, &issues), decide(run, &own));
  }

  #[test]
  fn runs_outside_main_and_jobs_without_a_result_change_nothing(run in any_run(), issues in vec(any_issue(), 0..12)) {
    let ignored = run.trigger == RunTrigger::Other
      || matches!(run.conclusion, JobConclusion::Skipped | JobConclusion::Cancelled);
    prop_assume!(ignored);
    prop_assert_eq!(decide(run, &issues), IssueAction::NoOp);
  }

  #[test]
  fn the_registry_passes_only_when_every_file_is_classified_once(
    counts in vec((0_usize..3, 0_usize..3, ANY), 0..12),
  ) {
    let listings: Vec<_> = counts
      .iter()
      .map(|&(monitored, ignored, has_reason)| WorkflowListing { monitored, ignored, has_reason })
      .collect();
    let classified = counts.iter().all(|&count| matches!(count, (1, 0, _) | (0, 1, true)));
    prop_assert_eq!(validate_workflow_registry(&listings).is_ok(), classified);
  }
}
