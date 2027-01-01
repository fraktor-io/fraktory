//! What recording the skipped review of `CodeRabbit` did.

/// What recording on the pull request that the review of `CodeRabbit` was skipped did.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SkipComment {
  /// The pull request has our comment about the head: it was posted now, or an earlier run had posted it.
  Recorded,
  /// The comments could not be read, or the comment could not be posted.
  Failed,
}
