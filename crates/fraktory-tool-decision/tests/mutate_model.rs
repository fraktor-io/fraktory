//! Examples and properties of the decisions of the mutation testing of the `.qnt` models.
//!
//! The properties are the invariants of `models/tooling/mutate_model.qnt`, and `verification/lean/
//! FraktoryVerification/Tooling/MutateModel.lean` proves them on the translated functions.

use fraktory_tool_decision::mutate_model::{
  changes::{any_relevant, decide, relevant, Need, Observations, Reason, Step},
  judge,
  shard::{
    effective_shard_count, item_in_shard, mutate_model_gate_passes, next_item_in_shard, parse_shard_count,
    shard_for_item, ShardSpec, DEFAULT_MUTATION_SHARDS, MAX_MUTATION_SHARDS,
  },
  Expectation, ItemAt, Mbt, MbtVerdict, Mismatch, MismatchAt, Occurrence,
};
use proptest::{collection, option, prelude::*};

const HEADING: &str = "Specification and implementation states diverge";

fn read(output: &str) -> Option<(String, String)> {
  MismatchAt::read(output.as_bytes()).map(|mismatch| {
    let item = match mismatch.item {
      | ItemAt::Parse => "parse".to_owned(),
      | ItemAt::Field(span) => output[span.range()].to_owned(),
    };
    (output[mismatch.action.range()].to_owned(), item)
  })
}

fn pair(action: &str, item: &str) -> Option<(String, String)> {
  Some((action.to_owned(), item.to_owned()))
}

#[test]
fn the_last_action_before_the_heading_and_the_first_removed_field_after_it_diverged() {
  let output = format!(
    "Action taken: init\nAction taken: resolveShape\n{HEADING}\n--- specification\n+++ implementation\n@@ -1,3 +1,3 @@\n \
     State {{\n-    handler_text: \"tool\",\n+    handler_text: \"codergen\",\n-    shape_text: \"x\",\n }}\nAction taken: \
     later\n"
  );
  assert_eq!(read(&output), pair("resolveShape", "handler_text"));
}

#[test]
fn a_parse_failure_before_the_heading_wins() {
  let output = format!(
    "Error: driver parse failed: action=resolveShape Shape::parse(\"x\")\nAction taken: init\n{HEADING}\n-  a: 1,"
  );
  assert_eq!(read(&output), pair("resolveShape", "parse"));
  let output = format!("Action taken: init\n{HEADING}\n-  a: 1,\ndriver parse failed: action=resolveShape x");
  assert_eq!(read(&output), pair("init", "a"));
}

#[test]
fn a_parse_marker_needs_a_space_after_the_action() {
  assert_eq!(read("driver parse failed: action=resolveShape"), None);
  assert_eq!(read("driver parse failed: action=resolveShape:x driver parse failed: action=b x"), pair("b", "parse"));
  assert_eq!(read("driver parse failed: action=1a x"), None);
}

#[test]
fn an_output_without_an_action_or_a_removed_field_names_no_divergence() {
  assert_eq!(read(""), None);
  assert_eq!(read(&format!("{HEADING}\n-    a: 1,")), None);
  assert_eq!(read(&format!("Action taken: a\n{HEADING}\n+    a: 1,")), None);
  assert_eq!(read(&format!("Action taken: a\n{HEADING}\n--- specification\n")), None);
}

#[test]
fn whitespace_after_the_dash_may_cross_lines_as_javascript_matches_it() {
  assert_eq!(read(&format!("Action taken: a\n{HEADING}\n-\n  field:")), pair("a", "field"));
  assert_eq!(read(&format!("Action taken: a\n{HEADING}\r-\u{2028}field:")), pair("a", "field"));
  assert_eq!(read(&format!("Action taken: a\n{HEADING}\u{2029}\u{a0}-\u{3000}field:")), pair("a", "field"));
  assert_eq!(read(&format!("Action taken: a\n{HEADING} -  field:")), None);
}

#[test]
fn action_names_are_matched_without_overlaps() {
  assert_eq!(read(&format!("Action taken: Action taken: b\n{HEADING}\n- f:")), pair("Action", "f"));
  assert_eq!(read(&format!("Action taken: aSpecification\n{HEADING}\n- f:")), pair("aSpecification", "f"));
  assert_eq!(read(&format!("Action taken: a{HEADING}\n- f:")), pair("a", "f"));
}

#[test]
fn occurrences_do_not_overlap() {
  assert_eq!(Occurrence::of(b"aaaa", b"aa"), Occurrence::Times(2));
  assert_eq!(Occurrence::of(b"aaaa", b"aaa"), Occurrence::Once(0));
  assert_eq!(Occurrence::of(b"xaab", b"aa"), Occurrence::Once(1));
  assert_eq!(Occurrence::of(b"abc", b"d"), Occurrence::Times(0));
  assert_eq!(Occurrence::of(b"abc", b""), Occurrence::EmptyNeedle);
  assert_eq!(Occurrence::of(b"", b"a"), Occurrence::Times(0));
}

fn decided(event: &str, base: &str, base_is_commit: bool, changed: &[&str]) -> Reason {
  let listing: Vec<u8> = changed.iter().flat_map(|path| path.bytes().chain([0])).collect();
  let mut observations = Observations::NONE;
  for _ in 0..3 {
    match decide(event.as_bytes(), base.as_bytes(), &observations) {
      | Step::Finish(reason) => return reason,
      | Step::Observe(Need::BaseIsCommit) => observations.base_is_commit = Some(base_is_commit),
      | Step::Observe(Need::RelevantChange) => observations.relevant_change = Some(any_relevant(&listing, &[])),
    }
  }
  panic!("decide did not finish");
}

#[test]
fn only_pull_requests_look_at_the_changes() {
  for event in ["push", "workflow_dispatch", "schedule", "pull_request_target", "pull_requestx", "merge"] {
    assert_eq!(decided(event, "abc", true, &[]), Reason::EventAlwaysRuns);
  }
  assert_eq!(decided("pull_request", "abc", true, &["docs/a.md"]), Reason::Unchanged);
  assert_eq!(decided("merge_group", "abc", true, &[]), Reason::EventAlwaysRuns);
}

#[test]
fn a_missing_base_runs() {
  for base in ["", "0", "0000000000000000000000000000000000000000"] {
    assert_eq!(decided("pull_request", base, true, &[]), Reason::NoBase);
  }
  assert_eq!(decided("pull_request", "00a", false, &[]), Reason::NoBase);
  assert_eq!(decided("pull_request", "00a", true, &[]), Reason::Unchanged);
}

fn relevant_path(path: &str) -> bool {
  relevant(
    path.as_bytes(),
    0,
    path.len(),
    b"crates/fraktory-domain/src/attractor\0crates/fraktory-tool-decision/src/mutate_model",
  )
}

#[test]
fn relevant_paths_follow_the_pathspecs() {
  for path in [
    "crates/fraktory-domain/src/lib.rs",
    "Cargo.lock",
    "rust-toolchain.toml",
    "Cargo.toml",
    "xtask/Cargo.toml",
    "xtask/src/quint_verify.rs",
    "crates/fraktory-domain/Cargo.toml",
    "crates/fraktory-tool-decision/Cargo.toml",
    "crates/fraktory-tool-decision/src/lib.rs",
    "crates/quint-lean/Cargo.toml",
    "crates/quint-lean/src/other.rs",
    "scripts/mutate-model-changes.sh",
    "crates/fraktory-domain/src/attractor/timeout.rs",
    "crates/fraktory-tool-decision/src/mutate_model/changes/relevant.rs",
    "xtask/src/mutate_model.rs",
    "xtask/src/mutate_model/changes.rs",
    ".github/actions/quint-evaluator/action.yml",
    "mise.toml",
  ] {
    assert!(relevant_path(path), "{path}");
  }
  for path in [
    "models/a.qnt",
    "x.mutants.json",
    "modelsx/a.qnt",
    "a.mutants.jsonx",
    "mutants.json",
    "mise.toml.bak",
    "crates/fraktory-tool-decision/tests/mutate_model_mbt.rs",
    "xtask/src/mutate_modelx.rs",
    "scripts/mutate-model.mjs",
    "",
  ] {
    assert!(!relevant_path(path), "{path}");
  }
}

#[test]
fn relevant_looks_only_inside_the_given_range() {
  assert!(!relevant(b"models/a", 0, 5, b"models"));
  assert!(relevant(b"models/a", 0, 6, b"models"));
  assert!(relevant(b"xmodels", 1, 7, b"models"));
  assert!(!relevant(b"models", 3, 2, &[]));
  assert!(!relevant(b"models", 0, 7, &[]));
}

fn names() -> impl Strategy<Value = Option<usize>> {
  option::of(0..4_usize)
}

fn mbt() -> impl Strategy<Value = Mbt> {
  prop_oneof![
    Just(Mbt::Passed),
    Just(Mbt::Unreadable),
    (names(), names()).prop_map(|(action, item)| Mbt::Diverged(Mismatch { action, item })),
  ]
}

fn expectation() -> impl Strategy<Value = Expectation> {
  (0..4_usize, 0..4_usize).prop_map(|(action, item)| Expectation { action, item })
}

fn counts() -> impl Strategy<Value = Vec<u32>> {
  collection::vec(0..3_u32, 0..4)
}

/// An observation and a declaration that agree, so that the judge rejects the mutant.
fn rejected() -> impl Strategy<Value = (Vec<u32>, Mbt, Expectation)> {
  (collection::vec(0..2_u32, 0..4), expectation()).prop_map(|(counts, expectation)| {
    let mbt = Mbt::Diverged(Mismatch { action: Some(expectation.action), item: Some(expectation.item) });
    (counts, mbt, expectation)
  })
}

/// A judge that counts every failed test as rejected, the degeneration that fraktor-rs #969 warned of.
const fn any_failure_rejects(mbt: Mbt) -> bool {
  !matches!(mbt, Mbt::Passed)
}

proptest! {
  /// mutateModelInvariant: rejectedNeedsSameInvariants, rejectedNeedsMbtMismatch, matchingMutantIsRejected.
  #[test]
  fn rejected_exactly_when_the_invariants_and_the_divergence_match(
    violated in counts(),
    declared in counts(),
    mbt in mbt(),
    expectation in expectation(),
  ) {
    let verdict = judge(&violated, &declared, mbt, expectation);
    let mbt_matches = mbt
      == Mbt::Diverged(Mismatch { action: Some(expectation.action), item: Some(expectation.item) });
    prop_assert_eq!(verdict.invariants_match, violated == declared);
    prop_assert_eq!(verdict.mbt == MbtVerdict::Matched, mbt_matches);
    prop_assert_eq!(verdict.rejected(), violated == declared && mbt_matches);
  }

  /// rejectedNeedsSameInvariants: one invariant violated or declared more or less never counts as rejected.
  #[test]
  fn other_invariants_are_never_rejected((counts, mbt, expectation) in rejected(), index in 0..4_usize, up in any::<bool>()) {
    prop_assume!(index < counts.len());
    let mut declared = counts.clone();
    declared[index] = if up { declared[index] + 1 } else { declared[index].wrapping_sub(1) };
    prop_assume!(declared[index] != u32::MAX);
    prop_assert!(!judge(&counts, &declared, mbt, expectation).rejected());
  }

  /// rejectedNeedsMbtMismatch: a passing, unreadable, or other divergence never counts as rejected.
  #[test]
  fn other_divergences_are_never_rejected((counts, _, expectation) in rejected(), mbt in mbt()) {
    prop_assume!(mbt != Mbt::Diverged(Mismatch { action: Some(expectation.action), item: Some(expectation.item) }));
    prop_assert!(!judge(&counts, &counts, mbt, expectation).rejected());
  }

  /// controlsAreNotRejected: the controls of the self check change the declaration, so the judge does not reject
  /// them, while a judge that counts every failure would.
  #[test]
  fn controls_catch_a_judge_that_ignores_the_declaration((counts, mbt, expectation) in rejected()) {
    prop_assert!(judge(&counts, &counts, mbt, expectation).rejected());
    let control = expectation.other_item();
    prop_assert_ne!(control.item, expectation.item);
    prop_assert!(!judge(&counts, &counts, mbt, control).rejected());
    prop_assert!(any_failure_rejects(mbt));
    if let Some((first, _)) = counts.iter().enumerate().find(|(_, count)| **count > 0) {
      let mut dropped = counts.clone();
      dropped[first] -= 1;
      prop_assert!(!judge(&counts, &dropped, mbt, expectation).rejected());
    }
  }

  /// replacementHitsExactlyOnce, against `str::match_indices`, which also does not overlap.
  #[test]
  fn occurrences_count_as_match_indices(text in "[ab]{0,12}", needle in "[ab]{0,3}") {
    let expected = if needle.is_empty() {
      Occurrence::EmptyNeedle
    } else {
      let found: Vec<usize> = text.match_indices(needle.as_str()).map(|(at, _)| at).collect();
      if found.len() == 1 { Occurrence::Once(found[0]) } else { Occurrence::Times(found.len()) }
    };
    prop_assert_eq!(Occurrence::of(text.as_bytes(), needle.as_bytes()), expected);
  }

  /// Reading any output stays inside it and returns names that the patterns allow.
  #[test]
  fn read_returns_identifiers_inside_the_output(output in proptest::collection::vec(any::<u8>(), 0..200)) {
    if let Some(mismatch) = MismatchAt::read(&output) {
      let identifier = |bytes: &[u8]| {
        !bytes.is_empty()
          && (bytes[0].is_ascii_alphabetic() || bytes[0] == b'_')
          && bytes.iter().all(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
      };
      prop_assert!(identifier(&output[mismatch.action.range()]));
      if let ItemAt::Field(span) = mismatch.item {
        prop_assert!(identifier(&output[span.range()]));
      }
    }
  }

  #[test]
  fn required_change_runs(
    targets in proptest::collection::vec("[a-c]{1,3}(/x)?", 0..6),
    paths in proptest::collection::vec("[a-c]{1,3}(/x)?(/y)?", 0..8),
  ) {
    let expected = paths.iter().any(|p| targets.iter().any(|t| std::path::Path::new(p).starts_with(t)));
    let mut inputs = targets;
    let listing: Vec<u8> = paths.iter().flat_map(|path| path.bytes().chain([0])).collect();
    prop_assert_eq!(any_relevant(&listing, inputs.join("\0").as_bytes()), expected);
    inputs.reverse();
    inputs.extend_from_within(..);
    prop_assert_eq!(any_relevant(&listing, inputs.join("\0").as_bytes()), expected);
  }

  /// otherEventsAlwaysRun, noBaseRuns, skipNeedsNoRelevantChange, unchangedPullRequestSkips.
  #[test]
  fn changes_run_unless_a_comparable_pull_request_changed_nothing_relevant(
    event in prop_oneof![
      Just("pull_request".to_owned()),
      Just("merge_group".to_owned()),
      Just("push".to_owned()),
      Just("schedule".to_owned()),
      "[a-z_]{0,14}",
    ],
    base in prop_oneof![Just(String::new()), "0{1,4}", "[0-9a-f]{1,8}"],
    base_is_commit in any::<bool>(),
    relevant_change in any::<bool>(),
  ) {
    let comparable_event = event == "pull_request";
    let named = base.bytes().any(|byte| byte != b'0');
    let mut observations = Observations::NONE;
    let reason = loop {
      match decide(event.as_bytes(), base.as_bytes(), &observations) {
        | Step::Finish(reason) => break reason,
        | Step::Observe(Need::BaseIsCommit) => {
          prop_assert!(observations.base_is_commit.is_none());
          observations.base_is_commit = Some(base_is_commit);
        },
        | Step::Observe(Need::RelevantChange) => {
          prop_assert!(observations.relevant_change.is_none());
          observations.relevant_change = Some(relevant_change);
        },
      }
    };
    prop_assert_eq!(reason.runs(), !(comparable_event && named && base_is_commit && !relevant_change));
  }

  #[test]
  fn parse_shard_count_matches_canonical_oracle(
    raw in prop_oneof![
      Just(String::new()),
      Just("0".to_owned()),
      Just("04".to_owned()),
      Just("-1".to_owned()),
      Just("+4".to_owned()),
      Just(" 4".to_owned()),
      Just("4 ".to_owned()),
      Just("17".to_owned()),
      Just("999".to_owned()),
      (1usize..=MAX_MUTATION_SHARDS).prop_map(|n| n.to_string()),
      "[0-9A-Za-z +\\-]{0,8}",
    ]
  ) {
    let expected = if raw.is_empty() {
      Some(DEFAULT_MUTATION_SHARDS)
    } else if raw.starts_with('0') || !raw.bytes().all(|b| b.is_ascii_digit()) {
      None
    } else {
      raw.parse::<usize>().ok().filter(|n| (1..=MAX_MUTATION_SHARDS).contains(n))
    };
    prop_assert_eq!(parse_shard_count(raw.as_bytes()), expected);
  }

  #[test]
  fn shard_for_item_matches_reference_lpt_and_partitions_all_items_in_order(
    weights in proptest::collection::vec(0u64..1000, 0..32),
    requested in 0usize..24,
  ) {
    let shards = effective_shard_count(weights.len(), requested);
    if shards == 0 {
      for i in 0..weights.len() {
        prop_assert_eq!(shard_for_item(&weights, requested, i), None);
      }
      return Ok(());
    }
    let mut order: Vec<usize> = (0..weights.len()).collect();
    order.sort_by(|&a, &b| weights[b].cmp(&weights[a]).then_with(|| a.cmp(&b)));
    let mut loads = vec![0u64; shards];
    let mut expected = vec![0usize; weights.len()];
    for idx in order {
      let mut best_shard = 0;
      for s in 1..shards {
        if loads[s] < loads[best_shard] {
          best_shard = s;
        }
      }
      expected[idx] = best_shard;
      loads[best_shard] = loads[best_shard].saturating_add(weights[idx]);
    }
    for (i, &expected_shard) in expected.iter().enumerate() {
      prop_assert_eq!(shard_for_item(&weights, requested, i), Some(expected_shard));
      let matching: Vec<usize> = (0..shards).filter(|&s| item_in_shard(&weights, requested, i, s)).collect();
      prop_assert_eq!(matching, vec![expected_shard]);
    }
    let mut covered = vec![false; weights.len()];
    for s in 0..shards {
      let mut prev: Option<usize> = None;
      let mut cursor = 0;
      while let Some(idx) = next_item_in_shard(&weights, requested, s, cursor) {
        if let Some(p) = prev {
          prop_assert!(p < idx);
        }
        prop_assert_eq!(expected[idx], s);
        prop_assert!(!covered[idx]);
        covered[idx] = true;
        prev = Some(idx);
        cursor = idx + 1;
      }
    }
    prop_assert!(covered.into_iter().all(|c| c));
  }

  #[test]
  fn mutate_model_gate_passes_iff_plan_and_shards_succeed_with_nonzero_shards(
    plan in prop_oneof![Just("success"), Just("failure"), Just("cancelled"), Just("skipped"), Just("")],
    shard_count in 0usize..10,
    shards in prop_oneof![Just("success"), Just("failure"), Just("cancelled"), Just("skipped"), Just("")],
  ) {
    let want = plan == "success" && shard_count > 0 && shards == "success";
    prop_assert_eq!(mutate_model_gate_passes(plan.as_bytes(), shard_count, shards.as_bytes()), want);
  }
}

#[test]
fn shard_spec_parses_valid_pairs_and_rejects_malformed_or_out_of_range() {
  assert_eq!(ShardSpec::parse(b"0/1").map(|s| (s.index(), s.total())), Some((0, 1)));
  assert_eq!(ShardSpec::parse(b"0/4").map(|s| (s.index(), s.total())), Some((0, 4)));
  assert_eq!(ShardSpec::parse(b"3/4").map(|s| (s.index(), s.total())), Some((3, 4)));
  assert_eq!(ShardSpec::parse(b"15/16").map(|s| (s.index(), s.total())), Some((15, 16)));
  for bad in [
    b"".as_slice(),
    b"0",
    b"/4",
    b"0/",
    b"0/0",
    b"4/4",
    b"5/4",
    b"00/4",
    b"0/04",
    b"0/17",
    b" 0/4",
    b"0/4 ",
    b"0/4/1",
    b"-1/4",
  ] {
    assert_eq!(ShardSpec::parse(bad), None, "{:?}", String::from_utf8_lossy(bad));
  }
}

#[test]
fn weighted_lpt_balances_current_fourteen_definitions_across_four_shards() {
  let weights = [130u64, 16, 24, 120, 90, 20, 6, 64, 16, 48, 30, 49, 15, 12];
  let shards = effective_shard_count(weights.len(), DEFAULT_MUTATION_SHARDS);
  assert_eq!(shards, 4);
  let mut loads = [0u64; 4];
  for (i, &w) in weights.iter().enumerate() {
    let s = shard_for_item(&weights, DEFAULT_MUTATION_SHARDS, i).expect("assigned");
    loads[s] += w;
  }
  assert_eq!(loads, [162, 159, 160, 159]);
  assert_eq!(loads.iter().sum::<u64>(), 640);
  let max_load = *loads.iter().max().expect("non-empty");
  let min_load = *loads.iter().min().expect("non-empty");
  assert!(max_load <= 162, "max shard load should be well balanced: {loads:?}");
  assert!(max_load - min_load <= 3, "shard spread should be tight: {loads:?}");
}
