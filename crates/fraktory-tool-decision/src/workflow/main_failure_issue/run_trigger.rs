//! What started a workflow run.

/// The kind of event that started a workflow run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RunTrigger {
  /// A push to `main`.
  MainPush,
  /// A schedule, which always runs on `main`.
  Schedule,
  /// Any other event, such as a pull request or a merge group.
  Other,
}
