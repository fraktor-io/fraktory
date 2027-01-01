//! The next thing to observe.

use super::CommitId;

/// The next thing the caller has to observe and record in [`super::Observations`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Need {
  /// Read the pull request (number, head, state).
  PullRequest,
  /// Read the local `HEAD`.
  LocalHead,
  /// Read the required checks.
  RequiredChecks,
  /// Read the reviews of Codex and `CodeRabbit`, and how long the pull request has waited for them.
  BotReviews,
  /// Count the review threads.
  ReviewThreads,
  /// Record on the pull request that the merge goes on without the review of `CodeRabbit`, unless an earlier run
  /// recorded it for the head.
  CommentCodeRabbitSkipped {
    /// The commit that was not reviewed: the head of the pull request that was read.
    head: CommitId,
  },
  /// Read whether the base branch requires the merge queue, and whether the pull request is in it.
  MergeQueue,
  /// Put the pull request in the merge queue (`enqueuePullRequest`) pinned to the head, and read the state of the
  /// pull request.
  Enqueue {
    /// The commit to pin the request to (`expectedHeadOid`): the head of the pull request that was read.
    head: CommitId,
  },
  /// Run `gh pr merge --auto` pinned to the head and read the state of the pull request.
  AutoMerge {
    /// The commit to pin the merge to (`--match-head-commit`): the head of the pull request that was read.
    head: CommitId,
  },
  /// Run a plain merge pinned to the head and read the state of the pull request.
  PlainMerge {
    /// The commit to pin the merge to (`--match-head-commit`): the head of the pull request that was read.
    head: CommitId,
  },
}
