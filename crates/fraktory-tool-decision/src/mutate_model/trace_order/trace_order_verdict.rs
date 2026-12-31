//! Verdict for trace-order uniqueness of one mutant.

/// Whether a mutant produces a unique `(action, item)` divergence independent of trace-reading order.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TraceOrderVerdict {
  /// The unmutated model passed, at least one trace matched the declaration, and no trace differed or was unreadable.
  Unique,
  /// The unmutated model failed under the same test harness before mutant evaluation.
  UnmutatedFailed,
  /// Zero traces were collected or replayed.
  NoTraces,
  /// The per-category counts do not sum to `total_traces`.
  CountMismatch,
  /// No trace diverged at the declared `(action, item)`.
  NoMatchedTrace,
  /// At least one trace diverged at an undeclared `(action, item)`.
  AmbiguousDivergence,
  /// At least one trace ended with an unreadable failure, abnormal exit, signal, timeout, or harness violation.
  UnreadableTrace,
}

impl TraceOrderVerdict {
  /// Returns `true` if and only if the mutant is trace-order unique.
  #[must_use]
  pub const fn is_unique(self) -> bool {
    matches!(self, Self::Unique)
  }
}
