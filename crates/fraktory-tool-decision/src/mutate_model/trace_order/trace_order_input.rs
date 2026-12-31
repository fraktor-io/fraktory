//! Aggregated single-trace replay counts for one mutant.

/// Aggregated observations from replaying every collected trace individually for one mutant.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TraceOrderInput {
  /// Whether the unmutated model passed every collected trace under the same harness and seed.
  pub unmutated_ok: bool,
  /// Total number of traces collected and replayed for this mutant.
  pub total_traces: u32,
  /// Number of traces where the mutated model passed the model-based test.
  pub passed: u32,
  /// Number of traces where the mutated model diverged at the declared `(action, item)`.
  pub matched: u32,
  /// Number of traces where the mutated model diverged at an undeclared `(action, item)`.
  pub differs: u32,
  /// Number of traces that ended with an unreadable failure, abnormal exit, signal, timeout, or harness violation.
  pub unreadable: u32,
}

impl TraceOrderInput {
  /// Creates a new [`TraceOrderInput`] from the unmutated check outcome and per-trace counts.
  #[must_use]
  pub const fn new(
    unmutated_ok: bool,
    total_traces: u32,
    passed: u32,
    matched: u32,
    differs: u32,
    unreadable: u32,
  ) -> Self {
    Self { unmutated_ok, total_traces, passed, matched, differs, unreadable }
  }
}
