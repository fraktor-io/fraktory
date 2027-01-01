//! Why the decision finished.

use super::{checks::RequiredCheck, Outcome};

/// Why [`super::decide`] finished. Each reason has exactly one [`Outcome`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Reason {
  /// The pull request could not be read.
  PullRequestUnreadable,
  /// The pull request is closed or merged.
  PullRequestNotOpen,
  /// The head of the pull request differs from the local `HEAD`.
  HeadMismatch,
  /// A required check has not finished, or has not reported yet.
  CheckNotFinished(RequiredCheck),
  /// A required check did not pass.
  CheckFailed(RequiredCheck),
  /// Codex left no comment with the state of its review.
  CodexReviewAbsent,
  /// The comments could not be read, or the state in the comment of Codex is broken.
  CodexReviewUnreadable,
  /// The code review of Codex has not finished.
  CodexReviewNotFinished,
  /// The code review of Codex finished for a commit that is not the head.
  CodexReviewOutdated,
  /// `CodeRabbit` has not finished its review of the head, and the pull request has not waited long enough for it.
  CodeRabbitReviewNotFinished,
  /// There are more review threads than one page holds, so not all of them can be checked.
  TooManyReviewThreads,
  /// There is an unresolved review thread.
  UnresolvedReviewThreads,
  /// `--dry-run`: every check before the merge passed, and nothing was merged.
  DryRunPassed,
  /// That the review of `CodeRabbit` was skipped could not be recorded on the pull request.
  SkipCommentFailed,
  /// Whether the base branch requires the merge queue could not be read.
  MergeQueueUnreadable,
  /// The pull request is already in the merge queue.
  AlreadyInMergeQueue,
  /// GitHub refused to put the pull request in the merge queue.
  EnqueueRejected,
  /// GitHub accepted the request to put the pull request in the merge queue, but it is not in the queue.
  EnqueueUnconfirmed,
  /// `gh pr merge --auto` merged the pull request.
  MergedByAutoMerge,
  /// The pull request entered the merge queue.
  AddedToMergeQueue,
  /// `gh pr merge --auto` enabled auto-merge.
  AutoMergeEnabled,
  /// `gh pr merge --auto` succeeded, but neither a merge, the queue, nor auto-merge could be confirmed.
  AutoMergeUnconfirmed,
  /// The plain merge was refused.
  MergeRejected,
  /// The plain merge ran, but the pull request is not `MERGED`.
  MergeUnconfirmed,
  /// The plain merge merged the pull request.
  Merged,
}

impl Reason {
  /// The result word for this reason.
  #[must_use]
  pub const fn outcome(self) -> Outcome {
    match self {
      | Self::DryRunPassed | Self::MergedByAutoMerge | Self::Merged => Outcome::Success,
      | Self::AddedToMergeQueue | Self::AlreadyInMergeQueue | Self::AutoMergeEnabled => Outcome::PartialSuccess,
      | Self::CheckNotFinished(_)
      | Self::CodexReviewAbsent
      | Self::CodexReviewUnreadable
      | Self::CodexReviewNotFinished
      | Self::CodexReviewOutdated
      | Self::CodeRabbitReviewNotFinished => Outcome::Retry,
      | Self::PullRequestUnreadable
      | Self::PullRequestNotOpen
      | Self::HeadMismatch
      | Self::CheckFailed(_)
      | Self::TooManyReviewThreads
      | Self::UnresolvedReviewThreads
      | Self::SkipCommentFailed
      | Self::MergeQueueUnreadable
      | Self::EnqueueRejected
      | Self::EnqueueUnconfirmed
      | Self::AutoMergeUnconfirmed
      | Self::MergeRejected
      | Self::MergeUnconfirmed => Outcome::Fail,
    }
  }
}
