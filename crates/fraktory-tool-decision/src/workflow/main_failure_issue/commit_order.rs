//! Where the commit of a run stands relative to a recorded failure.

/// The commit of the run compared with the newest failed commit that an issue records.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CommitOrder {
  /// The commit of the run is an ancestor of the failed commit.
  Older,
  /// Both are the same commit.
  Same,
  /// The commit of the run descends from the failed commit.
  Newer,
  /// Neither commit descends from the other.
  Diverged,
}

impl CommitOrder {
  /// Whether a success at this commit shows that the recorded failure is gone.
  #[must_use]
  pub const fn recovers(self) -> bool {
    matches!(self, Self::Same | Self::Newer)
  }
}
