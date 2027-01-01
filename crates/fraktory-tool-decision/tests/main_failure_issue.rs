//! Example and property tests for `fraktory_tool_decision::workflow::main_failure_issue`.

use core::slice;

use fraktory_tool_decision::workflow::main_failure_issue::{
  all_failures_recovered, decide, validate_workflow_registry, CommitOrder, CompletionOrder, FailureComparison,
  IssueAction, JobConclusion, JobRun, RegistryFault, RunTrigger, TrackedIssue, WorkflowListing,
};
use proptest::{
  bool::ANY,
  collection::vec,
  prelude::*,
  sample::{select, Index},
};

const PUSH_FAILED: JobRun =
  JobRun { trigger: RunTrigger::MainPush, conclusion: JobConclusion::Failure, same_attempt_failed: true };
const PUSH_SUCCEEDED: JobRun =
  JobRun { trigger: RunTrigger::MainPush, conclusion: JobConclusion::Success, same_attempt_failed: false };
const FIXED: FailureComparison = compared(CommitOrder::Newer, CompletionOrder::Later);
const MONITORED: WorkflowListing = WorkflowListing { monitored: 1, ignored: 0, has_reason: false };
const IGNORED: WorkflowListing = WorkflowListing { monitored: 0, ignored: 1, has_reason: true };

const fn compared(commit_order: CommitOrder, completion_order: CompletionOrder) -> FailureComparison {
  FailureComparison { commit_order, completion_order }
}

/// An open automated issue of the job that records these failures.
fn open_issue(number: u64, failures: &[FailureComparison]) -> TrackedIssue {
  TrackedIssue { number, open: true, automated: true, same_job: true, records_run: false, failures: failures.to_vec() }
}

#[test]
fn a_failure_creates_one_issue_and_then_comments_on_it() {
  for trigger in [RunTrigger::MainPush, RunTrigger::Schedule] {
    for conclusion in [JobConclusion::Failure, JobConclusion::TimedOut] {
      let run = JobRun { trigger, conclusion, same_attempt_failed: true };
      assert_eq!(decide(run, &[]), IssueAction::CreateIssue);
      assert_eq!(decide(run, &[open_issue(182, &[FIXED])]), IssueAction::CommentExisting(182));
    }
  }
}

#[test]
fn a_failure_ignores_issues_of_people_other_jobs_and_closed_ones() {
  let issues = [
    TrackedIssue { automated: false, records_run: true, ..open_issue(182, &[FIXED]) },
    TrackedIssue { same_job: false, records_run: true, ..open_issue(182, &[FIXED]) },
    TrackedIssue { open: false, ..open_issue(182, &[FIXED]) },
  ];
  assert_eq!(decide(PUSH_FAILED, &issues), IssueAction::CreateIssue);
}

#[test]
fn a_notification_delivered_twice_changes_nothing_even_after_the_issue_was_closed() {
  for open in [true, false] {
    let recorded = TrackedIssue { open, records_run: true, ..open_issue(182, &[FIXED]) };
    assert_eq!(decide(PUSH_FAILED, slice::from_ref(&recorded)), IssueAction::NoOp);
    assert_eq!(decide(PUSH_FAILED, &[open_issue(182, &[FIXED]), recorded]), IssueAction::NoOp);
  }
}

#[test]
fn a_success_recovers_a_newer_commit_or_the_same_commit_after_the_failure() {
  let closes = |commit_order, completion_order| {
    decide(PUSH_SUCCEEDED, &[open_issue(182, &[compared(commit_order, completion_order)])])
      == IssueAction::CloseIssue(182)
  };
  for completion_order in [CompletionOrder::Earlier, CompletionOrder::Same, CompletionOrder::Later] {
    assert!(closes(CommitOrder::Newer, completion_order), "{completion_order:?}");
    assert!(!closes(CommitOrder::Older, completion_order), "{completion_order:?}");
    assert!(!closes(CommitOrder::Diverged, completion_order), "{completion_order:?}");
  }
  assert!(closes(CommitOrder::Same, CompletionOrder::Later));
  assert!(!closes(CommitOrder::Same, CompletionOrder::Earlier));
  assert_eq!(decide(PUSH_SUCCEEDED, &[]), IssueAction::NoOp);
}

#[test]
fn a_success_at_the_same_time_as_the_failure_on_the_same_commit_does_not_close() {
  let issue = open_issue(182, &[compared(CommitOrder::Same, CompletionOrder::Same)]);
  assert_eq!(decide(PUSH_SUCCEEDED, &[issue]), IssueAction::NoOp);
}

#[test]
fn a_success_does_not_close_when_a_job_of_the_same_name_failed_in_the_same_attempt() {
  for trigger in [RunTrigger::MainPush, RunTrigger::Schedule] {
    let run = JobRun { trigger, ..PUSH_SUCCEEDED };
    let issues = [open_issue(182, &[FIXED])];
    assert_eq!(decide(run, &issues), IssueAction::CloseIssue(182));
    assert_eq!(decide(JobRun { same_attempt_failed: true, ..run }, &issues), IssueAction::NoOp);
  }
}

#[test]
fn an_issue_without_a_recorded_failure_is_not_recovered() {
  assert!(!all_failures_recovered(&[]));
  assert_eq!(decide(PUSH_SUCCEEDED, &[open_issue(182, &[])]), IssueAction::NoOp);
}

// main は A -> B -> C。C と A の失敗を記録した後に、B の成功が届く。C の失敗はまだ残っている。
#[test]
fn a_success_between_two_failed_commits_does_not_close() {
  let failed_at_c = compared(CommitOrder::Older, CompletionOrder::Later);
  let failed_at_a = compared(CommitOrder::Newer, CompletionOrder::Later);
  for failures in [[failed_at_c, failed_at_a], [failed_at_a, failed_at_c]] {
    assert!(!all_failures_recovered(&failures));
    assert_eq!(decide(PUSH_SUCCEEDED, &[open_issue(182, &failures)]), IssueAction::NoOp);
  }
}

// D は B と系統が分かれているので、B の成功は D の失敗について何も示さない。
#[test]
fn a_success_does_not_close_an_issue_that_records_a_diverged_failure() {
  let failed_at_a = compared(CommitOrder::Newer, CompletionOrder::Later);
  let failed_at_d = compared(CommitOrder::Diverged, CompletionOrder::Later);
  for failures in [[failed_at_a, failed_at_d], [failed_at_d, failed_at_a]] {
    assert!(!all_failures_recovered(&failures));
    assert_eq!(decide(PUSH_SUCCEEDED, &[open_issue(182, &failures)]), IssueAction::NoOp);
  }
}

// 同じコミットで、t1 の失敗、t2 の成功（#1 を閉じる）、t3 の失敗（#2 を開く）の後に、t2 の成功がもう一度届く。
#[test]
fn a_redelivered_success_leaves_the_later_failure_open_and_retries_the_unfinished_close() {
  let failed_at_t3 = open_issue(2, &[compared(CommitOrder::Same, CompletionOrder::Earlier)]);
  // 回復のコメントを書いた後は、#1 がこの成功を記録済みのこともある。どちらでも結果は変わらない。
  for records_run in [false, true] {
    let failed_at_t1 =
      TrackedIssue { records_run, ..open_issue(1, &[compared(CommitOrder::Same, CompletionOrder::Later)]) };
    let closed = TrackedIssue { open: false, ..failed_at_t1.clone() };
    assert_eq!(decide(PUSH_SUCCEEDED, &[closed, failed_at_t3.clone()]), IssueAction::NoOp);
    // 回復のコメントの後で #1 を閉じる処理だけが失敗していたら、再配送でもう一度閉じる。
    assert_eq!(decide(PUSH_SUCCEEDED, &[failed_at_t3.clone(), failed_at_t1]), IssueAction::CloseIssue(1));
  }
}

// R1 の J が t1 に成功し、同じコミットの R2 の J が t2 に失敗して Issue ができる。R1 の一部だけを再実行すると、
// 流し直していない J の成功が、元の t1 のまま届く。
#[test]
fn a_partial_rerun_that_repeats_an_old_success_does_not_close() {
  let failed_at_t2 = open_issue(182, &[compared(CommitOrder::Same, CompletionOrder::Earlier)]);
  assert_eq!(decide(PUSH_SUCCEEDED, &[failed_at_t2]), IssueAction::NoOp);
}

// A の R1 の J が t1 に失敗し、B の成功が Issue を閉じる。R1 の一部だけを再実行すると、同じ (R1, t1) の失敗が届く。
#[test]
fn a_partial_rerun_that_repeats_a_recorded_failure_does_not_open_another_issue() {
  let recorded = compared(CommitOrder::Same, CompletionOrder::Same);
  let closed = TrackedIssue { open: false, records_run: true, ..open_issue(1, &[recorded]) };
  assert_eq!(decide(PUSH_FAILED, &[closed]), IssueAction::NoOp);
}

// t1 の成功のときは開いた Issue がなく、同じコミットの t2 の失敗で Issue ができた後に、t1 の成功がもう一度届く。
#[test]
fn a_redelivered_success_that_closed_nothing_does_not_close_a_later_failure() {
  let success = |issues: &[TrackedIssue]| decide(PUSH_SUCCEEDED, issues);
  assert_eq!(success(&[]), IssueAction::NoOp);
  let failed_at_t2 = open_issue(182, &[compared(CommitOrder::Same, CompletionOrder::Earlier)]);
  assert_eq!(success(&[failed_at_t2]), IssueAction::NoOp);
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
  fn any_failure()(
    commit_order in select(vec![CommitOrder::Older, CommitOrder::Same, CommitOrder::Newer, CommitOrder::Diverged]),
    completion_order in select(vec![CompletionOrder::Earlier, CompletionOrder::Same, CompletionOrder::Later]),
  ) -> FailureComparison {
    FailureComparison { commit_order, completion_order }
  }
}

prop_compose! {
  fn any_issue()(
    number: u64,
    open in ANY,
    automated in ANY,
    same_job in ANY,
    records_run in ANY,
    failures in vec(any_failure(), 0..4),
  ) -> TrackedIssue {
    TrackedIssue { number, open, automated, same_job, records_run, failures }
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
    same_attempt_failed in ANY,
  ) -> JobRun {
    JobRun { trigger, conclusion, same_attempt_failed }
  }
}

proptest! {
  #[test]
  fn issues_of_people_and_other_jobs_never_change_the_action(run in any_run(), issues in vec(any_issue(), 0..12)) {
    let own: Vec<_> = issues.iter().filter(|issue| issue.automated && issue.same_job).cloned().collect();
    prop_assert_eq!(decide(run, &issues), decide(run, &own));
  }

  #[test]
  fn a_failure_that_is_not_gone_blocks_the_recovery_wherever_it_is_recorded(
    failures in vec(any_failure(), 0..12),
    remaining in any_failure(),
    at: Index,
  ) {
    let gone = |failure: &FailureComparison| {
      matches!(
        (failure.commit_order, failure.completion_order),
        (CommitOrder::Newer, _) | (CommitOrder::Same, CompletionOrder::Later)
      )
    };
    prop_assert_eq!(all_failures_recovered(&failures), !failures.is_empty() && failures.iter().all(gone));
    prop_assume!(!gone(&remaining));
    let mut blocked = failures;
    blocked.insert(at.index(blocked.len() + 1), remaining);
    prop_assert!(!all_failures_recovered(&blocked));
  }

  #[test]
  fn a_success_closes_the_first_open_issue_of_the_job_whose_failures_are_all_gone(issues in vec(any_issue(), 0..12)) {
    let recovered = issues
      .iter()
      .find(|issue| issue.automated && issue.same_job && issue.open && all_failures_recovered(&issue.failures));
    let expected = recovered.map_or(IssueAction::NoOp, |issue| IssueAction::CloseIssue(issue.number));
    prop_assert_eq!(decide(PUSH_SUCCEEDED, &issues), expected);
  }

  #[test]
  fn a_failure_of_the_same_name_in_the_same_attempt_stops_a_success_and_changes_nothing_else(
    run in any_run(),
    issues in vec(any_issue(), 0..12),
  ) {
    let action = decide(JobRun { same_attempt_failed: true, ..run }, &issues);
    let alone = decide(JobRun { same_attempt_failed: false, ..run }, &issues);
    let expected = if run.conclusion == JobConclusion::Success { IssueAction::NoOp } else { alone };
    prop_assert_eq!(action, expected);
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
