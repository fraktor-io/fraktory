//! The check run of `CodeRabbit`.

use super::checks::{CheckRunConclusion, CheckRunStatus};

/// The latest check run of the app `coderabbitai` on the head of the pull request.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CodeRabbitCheck {
  /// The status of the check run.
  pub status: CheckRunStatus,
  /// The conclusion of the check run.
  pub conclusion: CheckRunConclusion,
  /// The seconds since the check run started.
  pub elapsed_secs: u64,
}

impl CodeRabbitCheck {
  /// Whether the check run reports a finished review.
  ///
  /// Only a completed run that succeeded does. A run that is rate limited (`neutral`), paused, or without files
  /// (`skipped`) is completed too, but nothing was reviewed.
  #[must_use]
  pub const fn review_completed(self) -> bool {
    match self.status {
      | CheckRunStatus::Completed => match self.conclusion {
        | CheckRunConclusion::Success => true,
        | CheckRunConclusion::Neutral | CheckRunConclusion::Skipped | CheckRunConclusion::Other => false,
      },
      | CheckRunStatus::Other => false,
    }
  }
}
