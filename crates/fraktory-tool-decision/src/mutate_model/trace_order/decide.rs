//! Pure aggregation and decision logic for mutant trace-order uniqueness.

use super::{TraceOrderInput, TraceOrderVerdict};
use crate::mutate_model::MbtVerdict;

/// Aggregates per-trace [`MbtVerdict`] classifications into a [`TraceOrderInput`].
///
/// Returns `None` if `verdicts.len()` exceeds `u32::MAX`, failing closed instead of saturating or truncating counts.
#[must_use]
pub const fn aggregate_counts(unmutated_ok: bool, verdicts: &[MbtVerdict]) -> Option<TraceOrderInput> {
  let total_usize = verdicts.len();
  if total_usize > u32::MAX as usize {
    return None;
  }
  let mut passed: u32 = 0;
  let mut matched: u32 = 0;
  let mut differs: u32 = 0;
  let mut unreadable: u32 = 0;
  let mut index: usize = 0;
  while index < total_usize {
    match verdicts[index] {
      | MbtVerdict::Passed => passed += 1,
      | MbtVerdict::Matched => matched += 1,
      | MbtVerdict::Differs => differs += 1,
      | MbtVerdict::Unreadable => unreadable += 1,
    }
    index += 1;
  }
  Some(TraceOrderInput::new(unmutated_ok, total_usize as u32, passed, matched, differs, unreadable))
}

/// Evaluates whether one mutant is uniquely rejected across all individually replayed traces.
///
/// Returns [`TraceOrderVerdict::Unique`] if and only if all six conditions hold:
/// 1. `unmutated_ok == true`
/// 2. `total_traces > 0`
/// 3. `passed + matched + differs + unreadable == total_traces` (computed in `u64` without overflow)
/// 4. `unreadable == 0`
/// 5. `differs == 0`
/// 6. `matched >= 1`
#[must_use]
pub const fn decide(input: TraceOrderInput) -> TraceOrderVerdict {
  if !input.unmutated_ok {
    return TraceOrderVerdict::UnmutatedFailed;
  }
  if input.total_traces == 0 {
    return TraceOrderVerdict::NoTraces;
  }
  let sum = (input.passed as u64) + (input.matched as u64) + (input.differs as u64) + (input.unreadable as u64);
  if sum != input.total_traces as u64 {
    return TraceOrderVerdict::CountMismatch;
  }
  if input.unreadable > 0 {
    return TraceOrderVerdict::UnreadableTrace;
  }
  if input.differs > 0 {
    return TraceOrderVerdict::AmbiguousDivergence;
  }
  if input.matched == 0 {
    return TraceOrderVerdict::NoMatchedTrace;
  }
  TraceOrderVerdict::Unique
}

/// Aggregates a slice of per-trace [`MbtVerdict`] values and evaluates trace-order uniqueness.
///
/// Fails closed with [`TraceOrderVerdict::CountMismatch`] if `verdicts.len()` exceeds `u32::MAX`.
#[must_use]
pub const fn decide_verdicts(unmutated_ok: bool, verdicts: &[MbtVerdict]) -> TraceOrderVerdict {
  match aggregate_counts(unmutated_ok, verdicts) {
    | Some(input) => decide(input),
    | None => TraceOrderVerdict::CountMismatch,
  }
}
