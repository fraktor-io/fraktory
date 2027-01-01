//! The reviews of the bots.

use super::{CodeRabbitCheck, CodexReview};

/// The reviews of Codex and `CodeRabbit`, and how long the pull request has waited for them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BotReviews {
  /// The code review of Codex.
  pub codex: CodexReview,
  /// The latest check run of `CodeRabbit` on the head. `None` when the head has none.
  pub code_rabbit: Option<CodeRabbitCheck>,
  /// The seconds since the pull request became ready for review. `None` when it is a draft or cannot be read.
  pub ready_elapsed_secs: Option<u64>,
  /// The seconds since the first CI check run started on the head. `None` when there is none or it cannot be read.
  pub first_ci_elapsed_secs: Option<u64>,
}
