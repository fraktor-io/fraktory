//! When a job completed relative to a recorded failure.

/// The completion time of the job compared with the completion time of one failed job that an issue records.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CompletionOrder {
  /// The job completed before the failed job.
  Earlier,
  /// Both completed at the same time.
  Same,
  /// The job completed after the failed job.
  Later,
}
