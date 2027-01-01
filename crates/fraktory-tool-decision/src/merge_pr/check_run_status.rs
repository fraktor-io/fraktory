//! The status of a check run.

/// The `status` that GitHub reports for a check run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckRunStatus {
  /// `completed`.
  Completed,
  /// Any other status (`queued`, `in_progress`, or an unknown one).
  Other,
}
