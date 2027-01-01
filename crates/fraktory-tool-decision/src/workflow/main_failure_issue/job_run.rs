//! One finished job.

use super::{JobConclusion, RunTrigger};

/// What [`super::decide`] reads from one finished job.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct JobRun {
  /// What started the workflow run.
  pub trigger: RunTrigger,
  /// How the job finished.
  pub conclusion: JobConclusion,
  /// Whether a job of the same name, this one included, failed or ran out of time in the same attempt of the run.
  pub same_attempt_failed: bool,
}
