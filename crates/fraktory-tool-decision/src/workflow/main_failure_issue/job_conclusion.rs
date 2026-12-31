//! How a job finished.

/// The conclusion of a finished job.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JobConclusion {
  /// The job failed.
  Failure,
  /// The job ran out of time.
  TimedOut,
  /// The job succeeded.
  Success,
  /// The job did not run.
  Skipped,
  /// The job was cancelled.
  Cancelled,
}
