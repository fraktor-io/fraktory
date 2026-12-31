//! One issue compared with a finished job.

use alloc::vec::Vec;

use super::FailureComparison;

/// What [`super::decide`] reads from one issue, open or closed, relative to the finished job.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrackedIssue {
  /// The issue number.
  pub number: u64,
  /// Whether the issue is open.
  pub open: bool,
  /// Whether the issue carries the marker of automated creation.
  pub automated: bool,
  /// Whether the issue names the workflow and the job of the run.
  pub same_job: bool,
  /// Whether the issue already records this execution of the job, which its run and its completion time identify.
  pub records_run: bool,
  /// The finished job compared with every failure that the issue records.
  pub failures: Vec<FailureComparison>,
}

impl TrackedIssue {
  /// Whether automation owns this issue for the job. An issue that a person wrote never is.
  #[must_use]
  pub const fn tracks_job(&self) -> bool {
    self.automated && self.same_job
  }
}
