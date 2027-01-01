//! Checks the rules of the reference model `models/tooling/main_failure_issue.qnt` against
//! `fraktory_tool_decision::workflow::main_failure_issue`.

use anyhow::bail;
use fraktory_tool_decision::workflow::main_failure_issue::{
  all_failures_recovered, decide, validate_workflow_registry, CommitOrder, CompletionOrder, FailureComparison,
  IssueAction, JobConclusion, JobRun, RegistryFault, RunTrigger, TrackedIssue, WorkflowListing,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct Comparison {
  commit_order: String,
  completion_order: String,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct Issue {
  number: i64,
  open: bool,
  automated: bool,
  same_job: bool,
  records_run: bool,
  failures: Vec<Comparison>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct Listing {
  monitored: i64,
  ignored: i64,
  has_reason: bool,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct MainFailureIssueState {
  run_trigger: String,
  run_conclusion: String,
  run_same_attempt_failed: bool,
  run_issues: Vec<Issue>,
  action_kind: String,
  action_issue: i64,
  aggregate_failures: Vec<Comparison>,
  aggregate_recovered: bool,
  registry_listings: Vec<Listing>,
  registry_verdict: String,
  registry_index: i64,
}

impl Default for MainFailureIssueState {
  fn default() -> Self {
    Self {
      run_trigger: String::new(),
      run_conclusion: String::new(),
      run_same_attempt_failed: false,
      run_issues: Vec::new(),
      action_kind: String::new(),
      action_issue: 0,
      aggregate_failures: Vec::new(),
      aggregate_recovered: false,
      registry_listings: Vec::new(),
      registry_verdict: String::new(),
      registry_index: -1,
    }
  }
}

impl State<MainFailureIssueState> for MainFailureIssueState {
  fn from_driver(driver: &MainFailureIssueState) -> Result<Self> {
    Ok(driver.clone())
  }
}

fn parse_trigger(name: &str) -> Result<RunTrigger> {
  Ok(match name {
    | "MainPush" => RunTrigger::MainPush,
    | "Schedule" => RunTrigger::Schedule,
    | "Other" => RunTrigger::Other,
    | other => bail!("driver parse failed: action=decideIssue unknown trigger {other}"),
  })
}

fn parse_conclusion(name: &str) -> Result<JobConclusion> {
  Ok(match name {
    | "Failure" => JobConclusion::Failure,
    | "TimedOut" => JobConclusion::TimedOut,
    | "Success" => JobConclusion::Success,
    | "Skipped" => JobConclusion::Skipped,
    | "Cancelled" => JobConclusion::Cancelled,
    | other => bail!("driver parse failed: action=decideIssue unknown conclusion {other}"),
  })
}

fn compared(action: &str, comparison: &Comparison) -> Result<FailureComparison> {
  Ok(FailureComparison {
    commit_order: match comparison.commit_order.as_str() {
      | "Older" => CommitOrder::Older,
      | "Same" => CommitOrder::Same,
      | "Newer" => CommitOrder::Newer,
      | "Diverged" => CommitOrder::Diverged,
      | other => bail!("driver parse failed: action={action} unknown commit order {other}"),
    },
    completion_order: match comparison.completion_order.as_str() {
      | "Earlier" => CompletionOrder::Earlier,
      | "Same" => CompletionOrder::Same,
      | "Later" => CompletionOrder::Later,
      | other => bail!("driver parse failed: action={action} unknown completion order {other}"),
    },
  })
}

fn all_compared(action: &str, comparisons: &[Comparison]) -> Result<Vec<FailureComparison>> {
  comparisons.iter().map(|comparison| compared(action, comparison)).collect()
}

fn tracked(issue: &Issue) -> Result<TrackedIssue> {
  Ok(TrackedIssue {
    number: u64::try_from(issue.number)?,
    open: issue.open,
    automated: issue.automated,
    same_job: issue.same_job,
    records_run: issue.records_run,
    failures: all_compared("decideIssue", &issue.failures)?,
  })
}

/// The first `count` of the two failures that the model picks for one issue.
fn recorded_failures(count: usize, first: Comparison, second: Comparison) -> Vec<Comparison> {
  [first, second].into_iter().take(count).collect()
}

fn listing(listing: &Listing) -> Result<WorkflowListing> {
  Ok(WorkflowListing {
    monitored: usize::try_from(listing.monitored)?,
    ignored: usize::try_from(listing.ignored)?,
    has_reason: listing.has_reason,
  })
}

impl Driver for MainFailureIssueState {
  type State = Self;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::default(),
      decideIssue(
        trigger: String,
        conclusion: String,
        same_attempt_failed: bool,
        count: usize,
        open1: bool,
        automated1: bool,
        same_job1: bool,
        records_run1: bool,
        recorded1: usize,
        first1: Comparison,
        second1: Comparison,
        open2: bool,
        automated2: bool,
        same_job2: bool,
        records_run2: bool,
        recorded2: usize,
        first2: Comparison,
        second2: Comparison
      ) => {
        let mut issues = vec![
          Issue {
            number: 11,
            open: open1,
            automated: automated1,
            same_job: same_job1,
            records_run: records_run1,
            failures: recorded_failures(recorded1, first1, second1),
          },
          Issue {
            number: 22,
            open: open2,
            automated: automated2,
            same_job: same_job2,
            records_run: records_run2,
            failures: recorded_failures(recorded2, first2, second2),
          },
        ];
        issues.truncate(count);
        let run = JobRun {
          trigger: parse_trigger(&trigger)?,
          conclusion: parse_conclusion(&conclusion)?,
          same_attempt_failed,
        };
        let observed = issues.iter().map(tracked).collect::<Result<Vec<_>>>()?;
        let (kind, number) = match decide(run, &observed) {
          | IssueAction::NoOp => ("NoOp", 0),
          | IssueAction::CreateIssue => ("CreateIssue", 0),
          | IssueAction::CommentExisting(number) => ("CommentExisting", number),
          | IssueAction::CloseIssue(number) => ("CloseIssue", number),
        };
        self.run_trigger = trigger;
        self.run_conclusion = conclusion;
        self.run_same_attempt_failed = same_attempt_failed;
        self.run_issues = issues;
        self.action_kind = kind.to_owned();
        self.action_issue = i64::try_from(number)?;
      },
      aggregateFailures(recorded: usize, first: Comparison, second: Comparison) => {
        let failures = recorded_failures(recorded, first, second);
        self.aggregate_recovered = all_failures_recovered(&all_compared("aggregateFailures", &failures)?);
        self.aggregate_failures = failures;
      },
      checkRegistry(
        files: usize,
        monitored1: i64,
        ignored1: i64,
        has_reason1: bool,
        monitored2: i64,
        ignored2: i64,
        has_reason2: bool
      ) => {
        let mut listings = vec![
          Listing { monitored: monitored1, ignored: ignored1, has_reason: has_reason1 },
          Listing { monitored: monitored2, ignored: ignored2, has_reason: has_reason2 },
        ];
        listings.truncate(files);
        let observed = listings.iter().map(listing).collect::<Result<Vec<_>>>()?;
        let (verdict, index) = match validate_workflow_registry(&observed) {
          | Ok(()) => ("Valid", -1),
          | Err(RegistryFault::Unclassified(index)) => ("Unclassified", i64::try_from(index)?),
          | Err(RegistryFault::Duplicated(index)) => ("Duplicated", i64::try_from(index)?),
          | Err(RegistryFault::MissingReason(index)) => ("MissingReason", i64::try_from(index)?),
        };
        self.registry_listings = listings;
        self.registry_verdict = verdict.to_owned();
        self.registry_index = index;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/main_failure_issue.qnt", max_samples = 64, max_steps = 32, seed = "42")]
fn main_failure_issue_matches_model() -> impl Driver {
  MainFailureIssueState::default()
}

#[quint_run(spec = "../../models/tooling/main_failure_issue.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn main_failure_issue_matches_model_with_random_seed() -> impl Driver {
  MainFailureIssueState::default()
}
