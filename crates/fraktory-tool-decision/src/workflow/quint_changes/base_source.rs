//! Where the base of the comparison comes from.

use crate::workflow::equal;

/// Where the base of the comparison comes from, by the event that runs CI.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuintBaseSource {
  /// `pull_request`: the base commit of the pull request.
  PullRequest,
  /// `merge_group`: the base commit of the merge group.
  MergeGroup,
  /// `push`, `schedule`, `workflow_dispatch`, or any other event: every check runs.
  None,
}

impl QuintBaseSource {
  /// Picks the source from the event name.
  #[must_use]
  pub const fn of(event: &[u8]) -> Self {
    if equal(event, b"pull_request") {
      Self::PullRequest
    } else if equal(event, b"merge_group") {
      Self::MergeGroup
    } else {
      Self::None
    }
  }
}
