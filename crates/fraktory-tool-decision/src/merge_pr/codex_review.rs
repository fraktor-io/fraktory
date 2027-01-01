//! What the summary comment of Codex says.

use super::CommitId;

/// The code review that the summary comment of `chatgpt-codex-connector[bot]` on the pull request reports.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CodexReview {
  /// The bot left no comment with the state of its review.
  Absent,
  /// The comments could not be read, the state in the comment is broken, or it reports a completed review without a
  /// commit.
  Unreadable,
  /// The status of the code review is not `completed`.
  NotFinished,
  /// The status of the code review is `completed`.
  Completed {
    /// The commit that was reviewed. It may be older than the head.
    commit: CommitId,
  },
}
