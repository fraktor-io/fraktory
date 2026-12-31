//! Which checks run.

use super::FullRunReason;

/// Which checks run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VerifyScope {
  /// Every check.
  Full(FullRunReason),
  /// Only the checks of the changed models and of the models that import them, directly or through others. There may
  /// be none. [`super::mark_dependents`] finds them.
  Dependents,
}
