//! A finished job compared with one recorded failure.

use super::{CommitOrder, CompletionOrder};

/// Where the finished job stands relative to one failure that an issue records.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FailureComparison {
  /// The commit of the run compared with the failed commit.
  pub commit_order: CommitOrder,
  /// The completion time of the job compared with the completion time of the failed job.
  pub completion_order: CompletionOrder,
}

impl FailureComparison {
  /// Whether a success of the job shows that the recorded failure is gone.
  ///
  /// On the same commit, only a success that completed after the failure does. A partial rerun and a redelivered
  /// notification both report a success that completed before it.
  #[must_use]
  pub const fn recovers(self) -> bool {
    match self.commit_order {
      | CommitOrder::Newer => true,
      | CommitOrder::Same => matches!(self.completion_order, CompletionOrder::Later),
      | CommitOrder::Older | CommitOrder::Diverged => false,
    }
  }
}
