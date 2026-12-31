//! Examples and properties of the decisions of the GitHub Actions workflows.
//!
//! The properties are the invariants of `models/tooling/workflow_ops.qnt`, `models/tooling/workflow_ci.qnt`, and
//! `models/tooling/workflow_gate_veil.qnt`, and `verification/lean/FraktoryVerification/Tooling/Workflow.lean` proves
//! them on the translated functions.

use fraktory_tool_decision::merge_pr::CommitId;
use fraktory_tool_decision::workflow::{
  all_succeeded,
  lean_changes::{any_relevant, decide as lean_decide, relevant, BaseSource, Need, Observations, Reason, Step},
  merge_group_entries, merge_group_head, queue_pr_number, succeeded, test_merge, QueueEntry,
};
use proptest::prelude::*;

#[test]
fn a_test_merge_has_the_base_then_the_head() {
  let on_base = |header: &[u8], base: &[u8], head: &[u8]| test_merge(header, base, head, b"B", b"B", b"B");
  let header = "tree t\nparent B\nparent H\nauthor a\n\nparent X\n";
  assert!(on_base(header.as_bytes(), b"B", b"H"));
  assert!(!on_base(header.as_bytes(), b"H", b"B"));
  assert!(!on_base(header.as_bytes(), b"", b"H"));
  assert!(!on_base(b"tree t\nparent B\nparent H\nparent X\n", b"B", b"H"));
  assert!(!on_base(b"tree t\nparent B\n\nparent H\n", b"B", b"H"));
  assert!(on_base(b"parent  B\nparent H x", b"B", b"H"));
}

/// Issue #108: main moved from `B` to `N` before GitHub built the test merge, and the event still names `B`.
#[test]
fn a_test_merge_onto_main_after_the_base_of_the_event_passes() {
  let header = b"tree t\nparent N\nparent H\nauthor a\n\n";
  assert!(test_merge(header, b"B", b"H", b"N", b"N\nB\nA", b"N\nB\nA"));
  assert!(test_merge(header, b"B", b"H", b"N", b"N\nB\nA", b"M\nN\nB\nA"));
  assert!(test_merge(header, b"N", b"H", b"N", b"N\nB\nA", b"N\nB\nA"));
}

#[test]
fn a_test_merge_onto_anything_else_fails() {
  let header: &[u8] = b"tree t\nparent N\nparent H\nauthor a\n\n";
  let chain: &[u8] = b"N\nB\nA";
  let rejected: [(&str, [&[u8]; 6]); 11] = [
    ("the head of the event is not the second parent", [header, b"B", b"X", b"N", chain, chain]),
    ("main went back: the event names `M`, which follows `N`", [header, b"M", b"H", b"N", chain, b"M\nN\nB\nA"]),
    ("`N` is on a branch that forks from `B`, not on main", [header, b"B", b"H", b"N", chain, b"M\nB\nA"]),
    ("`N` is on a branch that does not pass `B`", [header, b"B", b"H", b"N", b"N\nA", b"N\nA"]),
    ("the chain is not the chain of the first parent", [header, b"B", b"H", b"N", b"B\nA", chain]),
    ("the chain is empty", [header, b"B", b"H", b"N", b"", chain]),
    ("the header has another first parent", [header, b"B", b"H", b"B", b"B\nA", chain]),
    ("the base only starts a line of the chain", [header, b"B", b"H", b"N", b"N\nBB\nA", chain]),
    ("one parent", [b"tree t\nparent N\n\n", b"B", b"H", b"N", chain, chain]),
    ("three parents", [b"tree t\nparent N\nparent H\nparent X\n\n", b"B", b"H", b"N", chain, chain]),
    ("an empty first parent", [b"tree t\nparent \nparent H\n\n", b"B", b"H", b"", b"\nB", b"\nB"]),
  ];
  for (name, [header, base, head, actual_base, first_parents, main_first_parents]) in rejected {
    assert!(!test_merge(header, base, head, actual_base, first_parents, main_first_parents), "{name}");
  }
}

#[test]
fn the_lean_checks_compare_with_the_base_of_the_event() {
  assert_eq!(BaseSource::of(b"pull_request"), BaseSource::PullRequest);
  assert_eq!(BaseSource::of(b"merge_group"), BaseSource::MergeGroup);
  assert_eq!(BaseSource::of(b"push"), BaseSource::Push);
  assert_eq!(BaseSource::of(b"schedule"), BaseSource::None);
  assert_eq!(BaseSource::of(b"workflow_dispatch"), BaseSource::None);
  assert_eq!(BaseSource::of(b"pull_request_target"), BaseSource::None);
}

#[test]
fn the_gate_allows_omitted_qnt_mutants_only_on_merge_group() {
  let ok = b"success";
  assert!(all_succeeded(b"pull_request", ok, ok, ok, ok, ok, ok, ok, ok));
  for bad in [b"".as_slice(), b"skipped", b"failure", b"cancelled"] {
    assert!(!all_succeeded(b"pull_request", ok, ok, ok, ok, ok, ok, bad, ok));
    assert!(!all_succeeded(b"pull_request", ok, ok, ok, ok, ok, ok, ok, bad));
    assert!(!all_succeeded(b"pull_request", ok, ok, ok, ok, ok, ok, bad, bad));
  }

  assert!(all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, ok, ok));
  assert!(all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, b"", b""));
  assert!(all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, ok, b""));
  assert!(all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, b"", ok));
  for bad in [b"skipped".as_slice(), b"failure", b"cancelled"] {
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, bad, b""));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, b"", bad));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, bad, ok));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, ok, ok, ok, bad));
  }

  for bad in [b"".as_slice(), b"skipped", b"failure", b"cancelled"] {
    assert!(!all_succeeded(b"merge_group", bad, ok, ok, ok, ok, ok, b"", b""));
    assert!(!all_succeeded(b"merge_group", ok, bad, ok, ok, ok, ok, b"", b""));
    assert!(!all_succeeded(b"merge_group", ok, ok, bad, ok, ok, ok, b"", b""));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, bad, ok, ok, b"", b""));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, bad, ok, b"", b""));
    assert!(!all_succeeded(b"merge_group", ok, ok, ok, ok, ok, bad, b"", b""));
    assert!(!all_succeeded(b"pull_request", ok, ok, bad, ok, ok, ok, ok, ok));
    assert!(!all_succeeded(b"pull_request", ok, ok, ok, bad, ok, ok, ok, ok));
  }

  assert!(!all_succeeded(b"", ok, ok, ok, ok, ok, ok, b"", b""));
  assert!(!all_succeeded(b"push", ok, ok, ok, ok, ok, ok, b"", b""));
  assert!(!all_succeeded(b"merge_group ", ok, ok, ok, ok, ok, ok, b"", b""));
}

#[test]
fn veil_changes_selects_base_only_for_pr_and_merge_group_and_detects_relevant_paths() {
  use fraktory_tool_decision::workflow::veil_changes::{self, VeilBaseSource};

  assert_eq!(VeilBaseSource::of(b"pull_request"), VeilBaseSource::PullRequest);
  assert_eq!(VeilBaseSource::of(b"merge_group"), VeilBaseSource::MergeGroup);
  assert_eq!(VeilBaseSource::of(b"push"), VeilBaseSource::None);
  assert_eq!(VeilBaseSource::of(b"workflow_dispatch"), VeilBaseSource::None);
  assert_eq!(VeilBaseSource::of(b"schedule"), VeilBaseSource::None);

  for relevant_path in [
    "models/attractor/value_rules.qnt",
    "models/attractor/types.qnt",
    "mise.toml",
    "Cargo.toml",
    "Cargo.lock",
    ".cargo/config.toml",
    "rust-toolchain.toml",
    "xtask/src/weekly.rs",
    "xtask/src/ci.rs",
    "crates/fraktory-tool-decision/src/lib.rs",
    "crates/fraktory-tool-decision/src/workflow.rs",
    "crates/fraktory-tool-decision/src/workflow/veil_changes/relevant.rs",
    "crates/fraktory-tool-decision/src/mutate_model.rs",
    "crates/fraktory-tool-decision/src/mutate_model/changes.rs",
    "crates/fraktory-tool-decision/src/mutate_model/changes/relevant.rs",
    "crates/fraktory-tool-decision/src/gate.rs",
    "crates/fraktory-tool-decision/src/gate/bytes.rs",
    "crates/fraktory-tool-decision/Cargo.toml",
    ".github/workflows/ci.yml",
    ".github/workflows/main-pr-ci.yml",
  ] {
    assert!(
      veil_changes::relevant(relevant_path.as_bytes(), 0, relevant_path.len()),
      "expected Veil-relevant: {relevant_path}"
    );
  }
  for unrelated_path in [
    "docs/tooling.md",
    "models/tooling/gate.qnt",
    "models/attractor/value_rules.mutants.json",
    "crates/fraktory-domain/src/attractor/timeout.rs",
    ".github/workflows/security.yml",
    "mise.toml.bak",
  ] {
    assert!(
      !veil_changes::relevant(unrelated_path.as_bytes(), 0, unrelated_path.len()),
      "expected Veil-unrelated: {unrelated_path}"
    );
  }
}

#[test]
fn queue_refs_name_their_pull_request() {
  let number = |text: &str| queue_pr_number(text.as_bytes()).map(|(start, end)| text[start..end].to_owned());
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-85-0123abcdef"), Some("85".to_owned()));
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-007-f"), Some("007".to_owned()));
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-85-ABC"), None);
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-85-"), None);
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-85"), None);
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr--abc"), None);
  assert_eq!(number("refs/heads/gh-readonly-queue/main/pr-1-2-3"), None);
  assert_eq!(number("refs/heads/gh-readonly-queue/dev/pr-85-abc"), None);
}

/// The pathspecs of `lean_changes::relevant` (excluding the dynamic `crates/<pkg>/{src,Cargo.toml}` and
/// `tools/<pkg>/{src,Cargo.toml}` rules).
const LEAN_PATHSPECS: [&str; 13] = [
  "Cargo.toml",
  "Cargo.lock",
  "rust-toolchain.toml",
  "docs/lean-allowlist.tsv",
  "verification/lean",
  "mise.toml",
  "scripts/verify-lean.sh",
  "models",
  "crates/quint-lean",
  "xtask",
  ".github/actions/quint-evaluator",
  ".github/workflows/ci.yml",
  ".github/workflows/main-pr-ci.yml",
];

fn is_crate_or_tool_relevant(path: &str) -> bool {
  let segs: Vec<&str> = path.split('/').collect();
  segs.len() >= 3
    && (segs[0] == "crates" || segs[0] == "tools")
    && !segs[1].is_empty()
    && (segs[2] == "src" || segs[2] == "Cargo.toml")
}

fn path() -> impl Strategy<Value = String> {
  let part = proptest::sample::select(vec![
    "crates",
    "fraktory-domain",
    "fraktory-tool-decision",
    "src",
    "tests",
    "Cargo.toml",
    "verification",
    "lean",
    "leanx",
    "mise.toml",
    "scripts",
    "verify-lean.sh",
    "models",
    "quint-lean",
    "xtask",
    ".github",
    "workflows",
    "ci.yml",
    "main-pr-ci.yml",
    "security.yml",
    "actions",
    "quint-evaluator",
    "docs",
  ]);
  proptest::collection::vec(part, 1..5).prop_map(|parts| parts.join("/"))
}

/// The parents of the header, the event base, the event head, the first parent, and the first-parent chains of the
/// checkout and of main.
type TestMergeInput =
  (Vec<&'static str>, &'static str, &'static str, &'static str, Vec<&'static str>, Vec<&'static str>);

/// Inputs to `test_merge`: half drawn field by field, which rarely makes a test merge, and half drawn as GitHub builds
/// one, onto main at or after the event base, so that both outcomes are common.
fn test_merge_inputs() -> impl Strategy<Value = TestMergeInput> {
  let drawn = (
    proptest::collection::vec(proptest::sample::select(vec!["B", "N", "H", "X", ""]), 0..4),
    proptest::sample::select(vec!["B", "N", "H", ""]),
    proptest::sample::select(vec!["B", "H", ""]),
    proptest::sample::select(vec!["B", "N", "X", ""]),
    proptest::collection::vec(proptest::sample::select(vec!["B", "N", "X", "NB"]), 0..4),
    proptest::collection::vec(proptest::sample::select(vec!["B", "N", "X", "NB"]), 0..4),
  );
  let built = (
    any::<bool>(),
    proptest::collection::vec(proptest::sample::select(vec!["B", "X", "NB"]), 0..3),
    proptest::collection::vec(proptest::sample::select(vec!["B", "N", "X", "NB"]), 0..3),
    any::<prop::sample::Index>(),
  )
    .prop_map(|(moved, older, mut main_first_parents, at)| {
      let actual_base = if moved { "N" } else { "B" };
      let mut first_parents = vec![actual_base];
      if moved {
        first_parents.push("B");
      }
      first_parents.extend(older);
      main_first_parents.insert(at.index(main_first_parents.len() + 1), actual_base);
      (vec![actual_base, "H"], "B", "H", actual_base, first_parents, main_first_parents)
    });
  prop_oneof![drawn, built]
}

#[test]
fn queue_rejects_one_fault_at_a_time() {
  let [a, b, c, d] = [0, 1, 2, 3].map(|n| CommitId([n; 20]));
  let first = QueueEntry { number: 1, base: a, head: b, commits: 1 };
  let second = QueueEntry { number: 2, base: b, head: c, commits: 1 };
  let entries = [first, second];
  let history = [(b, a), (c, b)];
  assert_eq!(merge_group_entries(&entries, a, c, 2, &history), Some((0, 2)));
  for (fault, items, chain) in [
    ("duplicate number", [QueueEntry { number: 2, ..first }, second], &history[..]),
    ("duplicate head", [QueueEntry { head: c, ..first }, second], &history[..]),
    ("zero number", [QueueEntry { number: 0, ..first }, second], &history[..]),
    ("reversed entries", [second, first], &history[..]),
    ("trailing commit", entries, &[(b, a), (c, b), (d, c)][..]),
    ("wrong parent", entries, &[(b, a), (c, a)][..]),
  ] {
    assert_eq!(merge_group_entries(&items, a, c, 2, chain), None, "{fault}");
  }
}

proptest! {
  #![proptest_config(ProptestConfig { cases: 2000, ..ProptestConfig::default() })]

  #[test]
  fn queue_entries_partition_a_linear_history(
    first in 1usize..12, second in 1usize..12, limit in 0usize..13, gap in any::<bool>()
  ) {
    let end = first + second;
    let id = |n| CommitId([u8::try_from(n).unwrap();20]);
    let history = (1..=end).map(|i| (id(i),id(i-1))).collect::<Vec<_>>();
    let entries = [
      QueueEntry { number: 1, base: id(0), head: id(first), commits: first },
      QueueEntry { number: 2, base: id(if gap { 99 } else { first }), head: id(end), commits: limit },
    ];
    let group = merge_group_entries(&entries,id(0),id(end),2,&history);
    prop_assert_eq!(group, (!gap && second <= limit).then_some((0,2)));
  }

  /// workflow_ci.qnt: testMergeNeedsActualBaseThenHead, testMergeNeedsEventBaseInFirstParentChain,
  /// testMergeNeedsActualBaseOnMain, matchingTestMergePasses.
  #[test]
  fn a_test_merge_joins_the_head_to_main_at_or_after_the_base(
    (parents, base, head, actual_base, first_parents, main_first_parents) in test_merge_inputs(),
    before in proptest::sample::select(vec!["tree T\n", "", "tree T\nauthor A\n"]),
    after in proptest::sample::select(vec!["", "author A\n", "\nparent X\n", "committer C\n\nmessage\n"]),
  ) {
    let header = format!("{before}{}{after}", parents.iter().map(|parent| format!("parent {parent}\n")).collect::<String>());
    prop_assert_eq!(
      test_merge(
        header.as_bytes(),
        base.as_bytes(),
        head.as_bytes(),
        actual_base.as_bytes(),
        first_parents.join("\n").as_bytes(),
        main_first_parents.join("\n").as_bytes(),
      ),
      !base.is_empty()
        && !head.is_empty()
        && !actual_base.is_empty()
        && parents == [actual_base, head]
        && first_parents.first() == Some(&actual_base)
        && first_parents.contains(&base)
        && main_first_parents.contains(&actual_base)
    );
  }

  /// workflow.qnt: groupHeadNeedsSameCommit.
  #[test]
  fn the_merge_group_head_is_the_checkout(
    checkout in proptest::sample::select(vec!["", "a", "ab", "b"]),
    head in proptest::sample::select(vec!["", "a", "ab", "b"]),
  ) {
    prop_assert_eq!(merge_group_head(checkout.as_bytes(), head.as_bytes()), !head.is_empty() && checkout == head);
  }

  /// `relevant` matches the expanded Lean relevance rules (crates/tools src & Cargo.toml plus static pathspecs).
  #[test]
  fn relevant_paths_are_the_pathspecs(path in path()) {
    let want = is_crate_or_tool_relevant(&path)
      || LEAN_PATHSPECS.iter().any(|spec| path == *spec || path.starts_with(&format!("{spec}/")));
    prop_assert_eq!(relevant(path.as_bytes(), 0, path.len()), want);
  }

  /// workflow.qnt: leanNoBaseRuns, leanSkipNeedsNoRelevantChange, leanUnchangedSkips. The decision asks only for what
  /// it has not observed.
  #[test]
  fn the_lean_checks_skip_only_unchanged_comparable_bases(
    base in proptest::sample::select(vec!["", "0", "0000000000", "0a", "444fa33"]),
    base_is_commit in proptest::option::of(any::<bool>()),
    relevant_change in proptest::option::of(any::<bool>()),
  ) {
    let observations = Observations { base_is_commit, relevant_change };
    let named = base.bytes().any(|byte| byte != b'0');
    match lean_decide(base.as_bytes(), &observations) {
      | Step::Observe(Need::BaseIsCommit) => prop_assert!(named && base_is_commit.is_none()),
      | Step::Observe(Need::RelevantChange) => {
        prop_assert!(named && base_is_commit == Some(true) && relevant_change.is_none());
      },
      | Step::Finish(reason) => {
        if !named || base_is_commit == Some(false) {
          prop_assert_eq!(reason, Reason::NoBase);
        } else {
          prop_assert_eq!(reason, if relevant_change == Some(true) { Reason::Changed } else { Reason::Unchanged });
        }
        prop_assert_eq!(reason.runs(), reason != Reason::Unchanged);
      },
    }
  }

  #[test]
  fn any_relevant_finds_a_relevant_path(paths in proptest::collection::vec(path(), 0..4)) {
    let listing: Vec<u8> = paths.iter().flat_map(|path| path.bytes().chain([0])).collect();
    prop_assert_eq!(any_relevant(&listing), paths.iter().any(|path| relevant(path.as_bytes(), 0, path.len())));
  }

  /// workflow.qnt: gatePassesOnlyWhenAllSucceed, statusSuccessOnlyOnSuccess. Each result is `success` or, with
  /// probability one half, another word, so that a gate that misses one result is caught.
  #[test]
  fn the_gate_passes_only_when_every_result_is_success(
    event in proptest::sample::select(vec!["pull_request", "merge_group", "push", "", "merge_group "]),
    results in proptest::collection::vec(
      prop_oneof![
        Just("success"),
        proptest::sample::select(vec!["failure", "cancelled", "skipped", "", "Success", "success "]),
      ],
      8,
    ),
  ) {
    let attractor_ok = results[6] == "success" || (event == "merge_group" && results[6].is_empty());
    let tooling_ok = results[7] == "success" || (event == "merge_group" && results[7].is_empty());
    let want = results[..6].iter().all(|result| *result == "success") && attractor_ok && tooling_ok;
    prop_assert_eq!(
      all_succeeded(
        event.as_bytes(),
        results[0].as_bytes(),
        results[1].as_bytes(),
        results[2].as_bytes(),
        results[3].as_bytes(),
        results[4].as_bytes(),
        results[5].as_bytes(),
        results[6].as_bytes(),
        results[7].as_bytes(),
      ),
      want
    );
    prop_assert_eq!(succeeded(results[0].as_bytes()), results[0] == "success");
  }

  /// workflow.qnt: sweepNeverCancelsLiveOrUnknownBranch, sweepNeverCancelsOwnRunOrBranch,
  /// sweepCancelsOnlyStaleMergeGroup, sweepStaleMergeGroupCancels.
  #[test]
  fn sweep_cancels_only_stale_deleted_merge_group_runs(
    own_branch_live in any::<bool>(),
    branch_status_idx in 0u8..3u8,
    run_id in 1u64..4u64,
    own_run_id in 1u64..4u64,
    created_at in 10u64..15u64,
    own_created_at in 10u64..15u64,
    event in proptest::sample::select(vec!["merge_group", "pull_request", "push", "workflow_dispatch", ""]),
    status in proptest::sample::select(vec![
      "queued", "in_progress", "waiting", "pending", "requested", "completed", "cancelled", "",
    ]),
    head_branch in proptest::sample::select(vec![
      "gh-readonly-queue/main/pr-100-abc",
      "gh-readonly-queue/main/pr-101-def",
      "gh-readonly-queue/",
      "main",
      "feat/117-merge-group-sweep",
      "",
    ]),
    own_head_branch in proptest::sample::select(vec![
      "gh-readonly-queue/main/pr-100-abc",
      "gh-readonly-queue/main/pr-101-def",
      "main",
    ]),
  ) {
    use fraktory_tool_decision::workflow::sweep::{self, BranchStatus, Decision, RunMeta};

    let branch_status = match branch_status_idx {
      | 0 => BranchStatus::Live,
      | 1 => BranchStatus::Gone,
      | _ => BranchStatus::Unknown,
    };
    let meta = RunMeta {
      run_id,
      own_run_id,
      created_at,
      own_created_at,
      own_branch_live,
      branch_status,
    };
    let decision = sweep::decide(
      meta,
      event.as_bytes(),
      status.as_bytes(),
      head_branch.as_bytes(),
      own_head_branch.as_bytes(),
    );
    let unfinished = matches!(status, "queued" | "in_progress" | "waiting" | "pending" | "requested");
    let queue_branch = head_branch.starts_with("gh-readonly-queue/") && head_branch.len() > "gh-readonly-queue/".len();
    let want_cancel = own_branch_live
      && branch_status == BranchStatus::Gone
      && run_id != own_run_id
      && created_at < own_created_at
      && event == "merge_group"
      && unfinished
      && queue_branch
      && head_branch != own_head_branch;
    prop_assert_eq!(decision, if want_cancel { Decision::Cancel } else { Decision::Keep });
    prop_assert_eq!(decision.cancels(), want_cancel);
  }

  /// workflow.qnt: dailyApiErrorFailsClosed, dailyHealthyWithoutIssueIsNoOp,
  /// dailyFailureAvoidsDuplicateIssue, dailyRecoveryClosesExisting, dailyUnrelatedIssueNeverManaged.
  #[test]
  fn daily_trace_decisions_match_specification(
    trace_ok in any::<bool>(),
    spec_sections_ok in any::<bool>(),
    has_matching_open_issue in any::<bool>(),
    api_failed in any::<bool>(),
    prefix in "[^\x00]{0,20}",
    suffix in "[^\x00]{0,20}",
    embed_marker in any::<bool>(),
  ) {
    use fraktory_tool_decision::workflow::requirements_trace_daily::{
      self, DailyInput, IssueAction, MANAGED_ISSUE_MARKER,
    };

    let input = DailyInput::new(trace_ok, spec_sections_ok, has_matching_open_issue, api_failed);
    let action = requirements_trace_daily::decide(input);
    let expected = if api_failed {
      IssueAction::FailApiError
    } else if trace_ok && spec_sections_ok {
      if has_matching_open_issue {
        IssueAction::CloseIssue
      } else {
        IssueAction::NoOp
      }
    } else if has_matching_open_issue {
      IssueAction::UpdateIssue
    } else {
      IssueAction::OpenIssue
    };
    prop_assert_eq!(action, expected);
    prop_assert_eq!(
      action.mutates_issue(),
      matches!(action, IssueAction::OpenIssue | IssueAction::UpdateIssue | IssueAction::CloseIssue)
    );
    prop_assert_eq!(action.exits_cleanly(), matches!(action, IssueAction::NoOp | IssueAction::CloseIssue));

    let marker = core::str::from_utf8(MANAGED_ISSUE_MARKER).expect("marker is ASCII");
    let body = if embed_marker {
      format!("{prefix}{marker}{suffix}")
    } else {
      format!("{prefix}{suffix}")
    };
    prop_assert_eq!(requirements_trace_daily::is_managed_issue(body.as_bytes()), body.contains(marker));
  }
}
