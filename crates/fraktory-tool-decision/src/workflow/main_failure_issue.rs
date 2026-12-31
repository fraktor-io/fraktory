//! The decision that keeps one automated GitHub issue per failing workflow job of `main` (#199), and the check that
//! every workflow file is either monitored or ignored with a reason.
//!
//! The reference model is `models/tooling/main_failure_issue.qnt`.

mod commit_order;
mod completion_order;
mod decide;
mod failure_comparison;
mod issue_action;
mod job_conclusion;
mod job_run;
mod recovery;
mod registry_fault;
mod run_trigger;
mod tracked_issue;
mod validate;
mod workflow_listing;

pub use commit_order::CommitOrder;
pub use completion_order::CompletionOrder;
pub use decide::decide;
pub use failure_comparison::FailureComparison;
pub use issue_action::IssueAction;
pub use job_conclusion::JobConclusion;
pub use job_run::JobRun;
pub use recovery::all_failures_recovered;
pub use registry_fault::RegistryFault;
pub use run_trigger::RunTrigger;
pub use tracked_issue::TrackedIssue;
pub use validate::validate_workflow_registry;
pub use workflow_listing::WorkflowListing;
