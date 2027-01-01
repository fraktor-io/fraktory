//! The conclusion of a check run.

/// The `conclusion` that GitHub reports for a check run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CheckRunConclusion {
  /// `success`.
  Success,
  /// `neutral`, as in `Review rate limited`.
  Neutral,
  /// `skipped`, as in `No files to review` and `Review paused`.
  Skipped,
  /// Any other conclusion (`failure`, `cancelled`, or an unknown one), or none yet.
  Other,
}
