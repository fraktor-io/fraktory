//! Model-based tests for `models/tooling/workflow_ops.qnt` (merge queue PR ref & status, merge-group sweep,
//! ignored-tests audit, and daily requirements-trace issue management).

use std::fmt;

use fraktory_tool_decision::merge_pr::CommitId;
use fraktory_tool_decision::workflow::{
  ignored_tests::{self, AuditVerdict, EntryInput, EntryVerdict, IssueState},
  merge_group_entries, queue_pr_number,
  requirements_trace_daily::{self, DailyInput, IssueAction},
  succeeded,
  sweep::{self, BranchStatus, Decision, RunMeta},
  QueueEntry,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step as QuintStep};
use serde::Deserialize;

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct Entry {
  number: i64,
  start: i64,
  #[serde(rename = "endAt")]
  end_at: i64,
  commits: i64,
}

#[derive(Debug, Deserialize)]
struct Group {
  base: i64,
  tip: i64,
  #[serde(rename = "refNumber")]
  ref_number: i64,
  entries: Vec<Entry>,
}

impl Group {
  fn resolve(&self) -> Result<Vec<Entry>> {
    let id = |n: i64| -> Result<CommitId> { Ok(CommitId([u8::try_from(n)?; 20])) };
    let entries = self
      .entries
      .iter()
      .map(|e| {
        Ok(QueueEntry {
          number: u64::try_from(e.number)?,
          base: id(e.start)?,
          head: id(e.end_at)?,
          commits: usize::try_from(e.commits)?,
        })
      })
      .collect::<Result<Vec<_>>>()?;
    let history = (self.base..self.tip).map(|parent| Ok((id(parent + 1)?, id(parent)?))).collect::<Result<Vec<_>>>()?;
    let range = merge_group_entries(&entries, id(self.base)?, id(self.tip)?, u64::try_from(self.ref_number)?, &history);
    Ok(match range {
      | Some((start, end)) => self.entries[start..end].to_vec(),
      | None => Vec::new(),
    })
  }
}

// 状態を複数行で表示しても、項目名と全 PR の値を同じ差分行に残す。
#[derive(Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct GroupResult(Vec<Entry>);

impl fmt::Debug for GroupResult {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
struct WorkflowOpsState {
  group_result: GroupResult,
  queue_number: String,
  status_success: bool,
  sweep_decision: String,
  ignored_entry_verdict: String,
  ignored_audit_verdict: String,
  daily_managed_issue: bool,
  daily_action: String,
  daily_mutates_issue: bool,
  daily_exits_cleanly: bool,
}

#[derive(Default)]
struct WorkflowOpsDriver {
  group_result: Vec<Entry>,
  queue_number: String,
  status_success: bool,
  sweep_decision: String,
  ignored_entry_verdict: String,
  ignored_audit_verdict: String,
  daily_managed_issue: bool,
  daily_action: String,
  daily_mutates_issue: bool,
  daily_exits_cleanly: bool,
}

impl State<WorkflowOpsDriver> for WorkflowOpsState {
  fn from_driver(driver: &WorkflowOpsDriver) -> Result<Self> {
    Ok(Self {
      group_result: GroupResult(driver.group_result.clone()),
      queue_number: driver.queue_number.clone(),
      status_success: driver.status_success,
      sweep_decision: driver.sweep_decision.clone(),
      ignored_entry_verdict: driver.ignored_entry_verdict.clone(),
      ignored_audit_verdict: driver.ignored_audit_verdict.clone(),
      daily_managed_issue: driver.daily_managed_issue,
      daily_action: driver.daily_action.clone(),
      daily_mutates_issue: driver.daily_mutates_issue,
      daily_exits_cleanly: driver.daily_exits_cleanly,
    })
  }
}

const fn sweep_decision_name(decision: Decision) -> &'static str {
  match decision {
    | Decision::Cancel => "Cancel",
    | Decision::Keep => "Keep",
  }
}

fn branch_status_of(name: &str) -> Result<BranchStatus> {
  Ok(match name {
    | "Live" => BranchStatus::Live,
    | "Gone" => BranchStatus::Gone,
    | "Unknown" => BranchStatus::Unknown,
    | other => return Err(anyhow::anyhow!("unknown branch status {other:?}")),
  })
}

fn issue_state_of(name: &str) -> Result<IssueState> {
  Ok(match name {
    | "Open" => IssueState::Open,
    | "Closed" => IssueState::Closed,
    | "Unknown" => IssueState::Unknown,
    | other => return Err(anyhow::anyhow!("unknown issue state {other:?}")),
  })
}

const fn entry_verdict_name(verdict: EntryVerdict) -> &'static str {
  match verdict {
    | EntryVerdict::AllowOpenIssue => "AllowOpenIssue",
    | EntryVerdict::AllowAllowlisted => "AllowAllowlisted",
    | EntryVerdict::RejectMissingReason => "RejectMissingReason",
    | EntryVerdict::RejectClosedIssue => "RejectClosedIssue",
    | EntryVerdict::RejectUnknownIssue => "RejectUnknownIssue",
    | EntryVerdict::RejectUnlistedReason => "RejectUnlistedReason",
  }
}

const fn audit_verdict_name(verdict: AuditVerdict) -> &'static str {
  match verdict {
    | AuditVerdict::Pass => "Pass",
    | AuditVerdict::FailApiError => "FailApiError",
    | AuditVerdict::FailRejectedEntries => "FailRejectedEntries",
    | AuditVerdict::FailStaleAllowlist => "FailStaleAllowlist",
    | AuditVerdict::FailRejectedAndStale => "FailRejectedAndStale",
  }
}

const fn daily_action_name(action: IssueAction) -> &'static str {
  match action {
    | IssueAction::NoOp => "NoOp",
    | IssueAction::OpenIssue => "OpenIssue",
    | IssueAction::UpdateIssue => "UpdateIssue",
    | IssueAction::CloseIssue => "CloseIssue",
    | IssueAction::FailApiError => "FailApiError",
  }
}

impl WorkflowOpsDriver {
  fn read_queue(&mut self, head_ref: &str, result: &str) {
    self.queue_number = queue_pr_number(head_ref.as_bytes())
      .and_then(|(start, end)| head_ref.get(start..end))
      .unwrap_or_default()
      .to_owned();
    self.status_success = succeeded(result.as_bytes());
  }

  #[allow(clippy::too_many_arguments)]
  fn decide_sweep(
    &mut self,
    own_branch_live: bool,
    branch_status: &str,
    run_id: i64,
    own_run_id: i64,
    created_at: i64,
    own_created_at: i64,
    event: &str,
    status: &str,
    head_branch: &str,
    own_head_branch: &str,
  ) -> Result {
    let meta = RunMeta {
      run_id: u64::try_from(run_id)?,
      own_run_id: u64::try_from(own_run_id)?,
      created_at: u64::try_from(created_at)?,
      own_created_at: u64::try_from(own_created_at)?,
      own_branch_live,
      branch_status: branch_status_of(branch_status)?,
    };
    let decision =
      sweep::decide(meta, event.as_bytes(), status.as_bytes(), head_branch.as_bytes(), own_head_branch.as_bytes());
    self.sweep_decision = sweep_decision_name(decision).to_owned();
    Ok(())
  }

  #[allow(clippy::too_many_arguments)]
  fn decide_ignored_tests(
    &mut self,
    has_reason: bool,
    has_issue_ref: bool,
    issue_state: &str,
    allowlisted: bool,
    rejected_entries: i64,
    stale_allowlist: i64,
    api_failed: bool,
  ) -> Result {
    let input = EntryInput::new(has_reason, has_issue_ref, issue_state_of(issue_state)?, allowlisted);
    let entry_verdict = ignored_tests::decide_entry(input);
    let audit_verdict =
      ignored_tests::decide_audit(u64::try_from(rejected_entries)?, u64::try_from(stale_allowlist)?, api_failed);
    self.ignored_entry_verdict = entry_verdict_name(entry_verdict).to_owned();
    self.ignored_audit_verdict = audit_verdict_name(audit_verdict).to_owned();
    Ok(())
  }

  fn decide_requirements_trace_daily(
    &mut self,
    trace_ok: bool,
    spec_sections_ok: bool,
    has_matching_open_issue: bool,
    api_failed: bool,
    issue_body: &str,
  ) {
    let input = DailyInput::new(trace_ok, spec_sections_ok, has_matching_open_issue, api_failed);
    let action = requirements_trace_daily::decide(input);
    self.daily_managed_issue = requirements_trace_daily::is_managed_issue(issue_body.as_bytes());
    self.daily_action = daily_action_name(action).to_owned();
    self.daily_mutates_issue = action.mutates_issue();
    self.daily_exits_cleanly = action.exits_cleanly();
  }
}

impl Driver for WorkflowOpsDriver {
  type State = WorkflowOpsState;

  fn step(&mut self, step: &QuintStep) -> Result {
    switch!(step {
      init => *self = Self::default(),
      resolveMergeGroup(sample: Group) => {
        self.group_result = sample.resolve().map_err(|error| {
          anyhow::anyhow!("driver parse failed: action=resolveMergeGroup invalid queue input: {error}")
        })?;
      },
      readQueue(head_ref: String, result: String) => self.read_queue(&head_ref, &result),
      decideSweep(
        own_branch_live: bool,
        branch_status: String,
        run_id: i64,
        own_run_id: i64,
        created_at: i64,
        own_created_at: i64,
        event: String,
        status: String,
        head_branch: String,
        own_head_branch: String
      ) => {
        self.decide_sweep(
          own_branch_live,
          &branch_status,
          run_id,
          own_run_id,
          created_at,
          own_created_at,
          &event,
          &status,
          &head_branch,
          &own_head_branch,
        )?;
      },
      decideIgnoredTests(
        has_reason: bool,
        has_issue_ref: bool,
        issue_state: String,
        allowlisted: bool,
        rejected_entries: i64,
        stale_allowlist: i64,
        api_failed: bool
      ) => {
        self.decide_ignored_tests(
          has_reason,
          has_issue_ref,
          &issue_state,
          allowlisted,
          rejected_entries,
          stale_allowlist,
          api_failed,
        )?;
      },
      decideRequirementsTraceDaily(
        trace_ok: bool,
        spec_sections_ok: bool,
        has_matching_open_issue: bool,
        api_failed: bool,
        issue_body: String
      ) => {
        self.decide_requirements_trace_daily(
          trace_ok,
          spec_sections_ok,
          has_matching_open_issue,
          api_failed,
          &issue_body,
        );
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/workflow_ops.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn workflow_ops_matches_model() -> impl Driver {
  WorkflowOpsDriver::default()
}

#[quint_run(spec = "../../models/tooling/workflow_ops.qnt", max_samples = 200, max_steps = 16)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn workflow_ops_matches_model_with_random_seed() -> impl Driver {
  WorkflowOpsDriver::default()
}

mod queue_mutations {
  use super::*;

  fn sample() -> Group {
    Group {
      base: 0,
      tip: 3,
      ref_number: 3,
      entries: vec![
        Entry { number: 7, start: 0, end_at: 2, commits: 2 },
        Entry { number: 3, start: 2, end_at: 3, commits: 2 },
      ],
    }
  }

  // Quint Connect は状態を {:#?} で表示し、変異検査は差分の削除行から項目名を読む。
  fn result_line(entries: Vec<Entry>) -> String {
    let driver = WorkflowOpsDriver { group_result: entries, ..Default::default() };
    let state = WorkflowOpsState::from_driver(&driver).unwrap();
    let display = format!("{state:#?}");
    display.lines().find(|line| line.trim_start().starts_with("group_result:")).unwrap().to_owned()
  }

  #[test]
  fn omitting_the_first_pr_changes_the_group_result_line() {
    let group = sample();
    let actual = group.resolve().unwrap();
    assert_eq!(actual, group.entries);
    assert_ne!(result_line(vec![group.entries[1].clone()]), result_line(actual));
  }

  #[test]
  fn reversing_the_prs_changes_the_group_result_line() {
    let group = sample();
    let actual = group.resolve().unwrap();
    let reversed = group.entries.into_iter().rev().collect();
    assert_ne!(result_line(reversed), result_line(actual));
  }

  #[test]
  fn rejecting_a_stacked_pr_changes_the_group_result_line() {
    let group = Group { base: 2, ..sample() };
    let actual = group.resolve().unwrap();
    assert_eq!(actual, group.entries[1..]);
    assert_ne!(result_line(Vec::new()), result_line(actual));
  }

  #[test]
  fn a_negative_commit_count_fails_to_parse() {
    let mut group = sample();
    group.entries[0].commits = -1;
    assert!(group.resolve().is_err());
  }
}
