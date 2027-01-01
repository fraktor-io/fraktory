//! The merge decision.

use super::{
  checks::CheckState, checks::RequiredCheck, AutoMerge, BotReviews, CodexReview, Enqueue, MergeQueue, Need,
  Observations, PlainMerge, PullRequest, Reason, Request, SkipComment, Step,
};

/// The number of review threads that one page holds. With more threads, not all of them can be checked.
pub const MAX_REVIEW_THREADS: u64 = 100;

/// The seconds that a pull request waits for the review of `CodeRabbit`. After them, the merge goes on without it.
pub const MAX_CODERABBIT_WAIT_SECS: u64 = 900;

const fn code_rabbit_completed(reviews: &BotReviews) -> bool {
  match reviews.code_rabbit {
    | None => false,
    | Some(check) => check.review_completed(),
  }
}

const fn shorter(left: u64, right: u64) -> u64 {
  if left < right {
    left
  } else {
    right
  }
}

/// How long the pull request has waited for `CodeRabbit`: the shortest time since it became ready, since CI first ran
/// on the head, and since the latest check run of `CodeRabbit` started on the head, if there is one.
///
/// When one of the first two is unknown, the wait has not started.
const fn code_rabbit_wait_secs(reviews: &BotReviews) -> u64 {
  let ready = match reviews.ready_elapsed_secs {
    | None => return 0,
    | Some(secs) => secs,
  };
  let first_ci = match reviews.first_ci_elapsed_secs {
    | None => return 0,
    | Some(secs) => secs,
  };
  let secs = shorter(ready, first_ci);
  match reviews.code_rabbit {
    | None => secs,
    | Some(check) => shorter(secs, check.elapsed_secs),
  }
}

/// Decides the next step of the merge from what has been observed so far.
///
/// The checks run in a fixed order, and the first one that does not pass finishes the decision: the pull request,
/// the local `HEAD` (only without a number), Fraktory CI Gate, the reviews of the bots, the review threads,
/// and then the merge (skipped with `--dry-run`).
/// When the next check needs something not observed yet, the step names it. A merge is always pinned to the head of
/// the pull request that was read.
///
/// The review of Codex must be completed for the head, however long it takes. `CodeRabbit` counts as completed only
/// when its check run succeeded. Otherwise the pull request waits for it, and after [`MAX_CODERABBIT_WAIT_SECS`] the
/// merge goes on once a comment on the pull request records that the review was skipped.
///
/// When the base branch requires the merge queue, the pull request is put in the queue (`enqueuePullRequest`) and
/// `gh pr merge` is never run: on such a branch `gh pr merge` asks for auto-merge, which stays on the pull request
/// without entering the queue when GitHub does not see it as mergeable. Whenever the last observation finds the pull
/// request in the merge queue, the merge has not finished yet, and the outcome is `PARTIAL_SUCCESS`.
#[must_use]
pub const fn decide(request: Request, observations: &Observations) -> Step {
  let head = match observations.pull_request {
    | None => return Step::Observe(Need::PullRequest),
    | Some(PullRequest::Unreadable) => return Step::Finish(Reason::PullRequestUnreadable),
    | Some(PullRequest::NotOpen) => return Step::Finish(Reason::PullRequestNotOpen),
    | Some(PullRequest::Open { head }) => head,
  };
  if !request.number_given {
    match observations.local_head {
      | None => return Step::Observe(Need::LocalHead),
      | Some(local_head) => {
        if !local_head.same(head) {
          return Step::Finish(Reason::HeadMismatch);
        }
      },
    }
  }
  let checks = match observations.required_checks {
    | None => return Step::Observe(Need::RequiredChecks),
    | Some(checks) => checks,
  };
  match checks.ci_gate {
    | CheckState::NotFinished => return Step::Finish(Reason::CheckNotFinished(RequiredCheck::CiGate)),
    | CheckState::Failed => return Step::Finish(Reason::CheckFailed(RequiredCheck::CiGate)),
    | CheckState::Passed => {},
  }
  let reviews = match &observations.bot_reviews {
    | None => return Step::Observe(Need::BotReviews),
    | Some(reviews) => reviews,
  };
  match reviews.codex {
    | CodexReview::Absent => return Step::Finish(Reason::CodexReviewAbsent),
    | CodexReview::Unreadable => return Step::Finish(Reason::CodexReviewUnreadable),
    | CodexReview::NotFinished => return Step::Finish(Reason::CodexReviewNotFinished),
    | CodexReview::Completed { commit } => {
      if !commit.same(head) {
        return Step::Finish(Reason::CodexReviewOutdated);
      }
    },
  }
  let code_rabbit_completed = code_rabbit_completed(reviews);
  if !code_rabbit_completed && code_rabbit_wait_secs(reviews) < MAX_CODERABBIT_WAIT_SECS {
    return Step::Finish(Reason::CodeRabbitReviewNotFinished);
  }
  let threads = match observations.review_threads {
    | None => return Step::Observe(Need::ReviewThreads),
    | Some(threads) => threads,
  };
  if threads.total > MAX_REVIEW_THREADS {
    return Step::Finish(Reason::TooManyReviewThreads);
  }
  if threads.unresolved > 0 {
    return Step::Finish(Reason::UnresolvedReviewThreads);
  }
  if request.dry_run {
    return Step::Finish(Reason::DryRunPassed);
  }
  if !code_rabbit_completed {
    match observations.skip_comment {
      | None => return Step::Observe(Need::CommentCodeRabbitSkipped { head }),
      | Some(SkipComment::Failed) => return Step::Finish(Reason::SkipCommentFailed),
      | Some(SkipComment::Recorded) => {},
    }
  }
  match observations.merge_queue {
    | None => return Step::Observe(Need::MergeQueue),
    | Some(MergeQueue::Unreadable) => return Step::Finish(Reason::MergeQueueUnreadable),
    | Some(MergeQueue::Queued) => return Step::Finish(Reason::AlreadyInMergeQueue),
    | Some(MergeQueue::Required) => match observations.enqueue {
      | None => return Step::Observe(Need::Enqueue { head }),
      | Some(Enqueue::Queued) => return Step::Finish(Reason::AddedToMergeQueue),
      | Some(Enqueue::Rejected) => return Step::Finish(Reason::EnqueueRejected),
      | Some(Enqueue::Unconfirmed) => return Step::Finish(Reason::EnqueueUnconfirmed),
    },
    | Some(MergeQueue::NotRequired) => {},
  }
  match observations.auto_merge {
    | None => return Step::Observe(Need::AutoMerge { head }),
    | Some(AutoMerge::Accepted { merged: true, .. }) => return Step::Finish(Reason::MergedByAutoMerge),
    | Some(AutoMerge::Accepted { in_queue: true, .. }) => return Step::Finish(Reason::AddedToMergeQueue),
    | Some(AutoMerge::Accepted { auto_merge_enabled: true, .. }) => return Step::Finish(Reason::AutoMergeEnabled),
    | Some(AutoMerge::Accepted { .. }) => return Step::Finish(Reason::AutoMergeUnconfirmed),
    | Some(AutoMerge::Rejected) => {},
  }
  match observations.plain_merge {
    | None => Step::Observe(Need::PlainMerge { head }),
    | Some(PlainMerge::Rejected) => Step::Finish(Reason::MergeRejected),
    | Some(PlainMerge::Unconfirmed) => Step::Finish(Reason::MergeUnconfirmed),
    | Some(PlainMerge::Queued) => Step::Finish(Reason::AddedToMergeQueue),
    | Some(PlainMerge::Merged) => Step::Finish(Reason::Merged),
  }
}
