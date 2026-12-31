//! Unit and property-based tests for `fraktory_tool_decision::mutate_model::trace_order`.

use fraktory_tool_decision::mutate_model::{
  trace_order::{aggregate_counts, decide, decide_verdicts, TraceOrderInput, TraceOrderVerdict},
  MbtVerdict,
};
use proptest::prelude::*;

#[test]
fn decides_every_rejection_reason_and_unique() {
  assert_eq!(decide(TraceOrderInput::new(false, 2, 1, 1, 0, 0)), TraceOrderVerdict::UnmutatedFailed);
  assert_eq!(decide(TraceOrderInput::new(true, 0, 0, 0, 0, 0)), TraceOrderVerdict::NoTraces);
  assert_eq!(decide(TraceOrderInput::new(true, 3, 1, 1, 0, 0)), TraceOrderVerdict::CountMismatch);
  assert_eq!(decide(TraceOrderInput::new(true, 2, 0, 1, 0, 1)), TraceOrderVerdict::UnreadableTrace);
  assert_eq!(decide(TraceOrderInput::new(true, 2, 0, 1, 1, 0)), TraceOrderVerdict::AmbiguousDivergence);
  assert_eq!(decide(TraceOrderInput::new(true, 2, 2, 0, 0, 0)), TraceOrderVerdict::NoMatchedTrace);
  assert_eq!(decide(TraceOrderInput::new(true, 2, 1, 1, 0, 0)), TraceOrderVerdict::Unique);
  assert!(TraceOrderVerdict::Unique.is_unique());
  assert!(!TraceOrderVerdict::AmbiguousDivergence.is_unique());
}

#[test]
fn u32_max_counts_do_not_overflow_and_fail_closed_as_count_mismatch() {
  let input = TraceOrderInput::new(true, u32::MAX, u32::MAX, u32::MAX, 0, 0);
  assert_eq!(decide(input), TraceOrderVerdict::CountMismatch);
  assert!(!decide(input).is_unique());
}

#[test]
fn aggregate_counts_and_decide_verdicts_handle_all_verdict_kinds() {
  assert_eq!(decide_verdicts(false, &[MbtVerdict::Matched]), TraceOrderVerdict::UnmutatedFailed);
  assert_eq!(decide_verdicts(true, &[]), TraceOrderVerdict::NoTraces);
  assert_eq!(decide_verdicts(true, &[MbtVerdict::Passed, MbtVerdict::Passed]), TraceOrderVerdict::NoMatchedTrace);
  assert_eq!(decide_verdicts(true, &[MbtVerdict::Passed, MbtVerdict::Matched]), TraceOrderVerdict::Unique);
  assert_eq!(
    decide_verdicts(true, &[MbtVerdict::Matched, MbtVerdict::Differs]),
    TraceOrderVerdict::AmbiguousDivergence
  );
  assert_eq!(decide_verdicts(true, &[MbtVerdict::Matched, MbtVerdict::Unreadable]), TraceOrderVerdict::UnreadableTrace);
  assert_eq!(
    aggregate_counts(true, &[MbtVerdict::Passed, MbtVerdict::Matched, MbtVerdict::Differs, MbtVerdict::Unreadable]),
    Some(TraceOrderInput::new(true, 4, 1, 1, 1, 1))
  );
}

fn arb_mbt_verdict() -> impl Strategy<Value = MbtVerdict> {
  prop_oneof![
    Just(MbtVerdict::Passed),
    Just(MbtVerdict::Matched),
    Just(MbtVerdict::Differs),
    Just(MbtVerdict::Unreadable),
  ]
}

proptest! {
  #[test]
  fn unique_iff_all_six_conditions_hold(
    unmutated_ok in any::<bool>(),
    total_traces in any::<u32>(),
    passed in any::<u32>(),
    matched in any::<u32>(),
    differs in any::<u32>(),
    unreadable in any::<u32>(),
  ) {
    let input = TraceOrderInput::new(unmutated_ok, total_traces, passed, matched, differs, unreadable);
    let verdict = decide(input);
    let sum = u64::from(passed) + u64::from(matched) + u64::from(differs) + u64::from(unreadable);
    let expected_unique = unmutated_ok
      && total_traces > 0
      && sum == u64::from(total_traces)
      && unreadable == 0
      && differs == 0
      && matched >= 1;
    prop_assert_eq!(verdict.is_unique(), expected_unique);
    prop_assert_eq!(verdict == TraceOrderVerdict::Unique, expected_unique);
    if !unmutated_ok {
      prop_assert_eq!(verdict, TraceOrderVerdict::UnmutatedFailed);
    }
    if unreadable > 0 || differs > 0 {
      prop_assert!(!verdict.is_unique());
    }
  }

  #[test]
  fn decide_verdicts_matches_slice_properties(
    unmutated_ok in any::<bool>(),
    verdicts in prop::collection::vec(arb_mbt_verdict(), 0..32),
  ) {
    let verdict = decide_verdicts(unmutated_ok, &verdicts);
    let has_matched = verdicts.iter().any(|v| matches!(v, MbtVerdict::Matched));
    let has_differs = verdicts.iter().any(|v| matches!(v, MbtVerdict::Differs));
    let has_unreadable = verdicts.iter().any(|v| matches!(v, MbtVerdict::Unreadable));
    let expected_unique = unmutated_ok && !verdicts.is_empty() && has_matched && !has_differs && !has_unreadable;
    prop_assert_eq!(verdict.is_unique(), expected_unique);
  }
}
