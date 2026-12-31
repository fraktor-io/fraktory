//! Example and property tests for `fraktory_tool_decision::workflow::quint_changes`.

use fraktory_tool_decision::workflow::quint_changes::{
  decide, mark_dependents, ChangedPath, FullRunReason, ModelImport, PathKind, QuintBaseSource, VerifyScope,
};
use proptest::{bool::ANY, collection::vec, prelude::*, sample::select};

const BASE: &[u8] = b"b3a75edc16be87378c7caceb4df2a4f454d2620a";

const INFRASTRUCTURE: [&str; 22] = [
  "mise.toml",
  "Cargo.toml",
  "Cargo.lock",
  ".cargo",
  "rust-toolchain.toml",
  "xtask",
  "crates/fraktory-tool-decision/Cargo.toml",
  "crates/fraktory-tool-decision/src/lib.rs",
  "crates/fraktory-tool-decision/src/workflow.rs",
  "crates/fraktory-tool-decision/src/workflow/bytes.rs",
  "crates/fraktory-tool-decision/src/workflow/quint_changes.rs",
  "crates/fraktory-tool-decision/src/workflow/quint_changes",
  "crates/fraktory-tool-decision/src/local_gate.rs",
  "crates/fraktory-tool-decision/src/local_gate",
  "crates/fraktory-tool-decision/src/mutate_model.rs",
  "crates/fraktory-tool-decision/src/mutate_model/changes.rs",
  "crates/fraktory-tool-decision/src/mutate_model/changes",
  "crates/fraktory-tool-decision/src/gate.rs",
  "crates/fraktory-tool-decision/src/gate",
  ".github/workflows/ci.yml",
  ".github/workflows/main-pr-ci.yml",
  ".github/actions/quint-evaluator",
];

fn import(importer: usize, imported: usize) -> ModelImport {
  ModelImport { importer, imported }
}

fn marked(changed: &[ChangedPath], imports: &[ModelImport], count: usize) -> Vec<bool> {
  let mut selected = vec![false; count];
  mark_dependents(changed, imports, &mut selected);
  selected
}

#[test]
fn only_pull_requests_and_merge_groups_have_a_base() {
  assert_eq!(QuintBaseSource::of(b"pull_request"), QuintBaseSource::PullRequest);
  assert_eq!(QuintBaseSource::of(b"merge_group"), QuintBaseSource::MergeGroup);
  for event in ["push", "schedule", "workflow_dispatch", "pull_request_target", "PULL_REQUEST", "pull_reques", ""] {
    assert_eq!(QuintBaseSource::of(event.as_bytes()), QuintBaseSource::None, "{event}");
  }
}

#[test]
fn each_unknown_asks_for_every_check() {
  use FullRunReason::{
    ChangesUnknown, EventAlwaysRuns, ImportsUnknown, InfrastructureChanged, NoBase, UnknownModelChanged,
  };
  let pr = QuintBaseSource::PullRequest;
  let model = [ChangedPath::Model(1)];
  let imports = [import(1, 0)];
  let known = (Some(&model[..]), Some(&imports[..]));
  let zeros = [b'0'; 40];
  let cases = [
    (EventAlwaysRuns, decide(QuintBaseSource::None, BASE, true, known.0, known.1, 2)),
    (NoBase, decide(pr, b"", true, known.0, known.1, 2)),
    (NoBase, decide(pr, &zeros, true, known.0, known.1, 2)),
    (NoBase, decide(pr, BASE, false, known.0, known.1, 2)),
    (ChangesUnknown, decide(pr, BASE, true, None, known.1, 2)),
    (InfrastructureChanged, decide(pr, BASE, true, Some(&[model[0], ChangedPath::Infrastructure]), known.1, 2)),
    (UnknownModelChanged, decide(pr, BASE, true, Some(&[model[0], ChangedPath::UnknownModel]), known.1, 2)),
    (UnknownModelChanged, decide(pr, BASE, true, Some(&[ChangedPath::Model(2)]), known.1, 2)),
    (ImportsUnknown, decide(pr, BASE, true, known.0, None, 2)),
    (ImportsUnknown, decide(pr, BASE, true, known.0, Some(&[import(1, 0), import(0, 1)]), 2)),
    (ImportsUnknown, decide(pr, BASE, true, known.0, Some(&[import(1, 1)]), 2)),
    (ImportsUnknown, decide(pr, BASE, true, known.0, Some(&[import(2, 0)]), 2)),
  ];
  for (reason, scope) in cases {
    assert_eq!(scope, VerifyScope::Full(reason));
  }
  for source in [pr, QuintBaseSource::MergeGroup] {
    assert_eq!(decide(source, BASE, true, known.0, known.1, 2), VerifyScope::Dependents);
    assert_eq!(decide(source, BASE, true, Some(&[]), Some(&[]), 0), VerifyScope::Dependents);
  }
}

#[test]
fn a_change_selects_the_models_that_import_it_through_others() {
  // types <- value_rules <- graph <- pipeline、value_rules <- dot、gate は独立。
  let imports = [import(1, 0), import(2, 0), import(2, 1), import(3, 0), import(3, 2), import(4, 0), import(4, 1)];
  let selects = |model| {
    let on = marked(&[ChangedPath::Model(model)], &imports, 6);
    (0..6).filter(|index| on[*index]).collect::<Vec<_>>()
  };
  assert_eq!(selects(0), [0, 1, 2, 3, 4]);
  assert_eq!(selects(1), [1, 2, 3, 4]);
  assert_eq!(selects(2), [2, 3]);
  assert_eq!(selects(3), [3]);
  assert_eq!(selects(4), [4]);
  assert_eq!(selects(5), [5]);
  assert_eq!(marked(&[ChangedPath::Unrelated], &imports, 6), [false; 6]);
}

#[test]
fn paths_are_sorted_by_what_the_checks_read() {
  for path in INFRASTRUCTURE {
    assert_eq!(PathKind::of(path.as_bytes()), PathKind::Infrastructure, "{path}");
  }
  for path in [
    "models/attractor/graph.qnt",
    "models/new/deep/model.qnt",
    "crates/quint-lean/tests/fixtures/small.qnt",
    "removed.qnt",
  ] {
    assert_eq!(PathKind::of(path.as_bytes()), PathKind::Model, "{path}");
  }
  for path in ["models/README.md", "models/tooling/gate.json", "models/mutants.json", "models"] {
    assert_eq!(PathKind::of(path.as_bytes()), PathKind::Infrastructure, "{path}");
  }
  for path in [
    "",
    "models/attractor/value_rules.mutants.json",
    "docs/testing.md",
    "crates/fraktory-domain/src/lib.rs",
    "crates/fraktory-tool-decision/src/workflow/veil_changes.rs",
    "crates/fraktory-tool-decision/tests/gate.rs",
    "xtask-notes.md",
    "mise.toml.bak",
    ".github/workflows/security.yml",
    "models-old/readme.md",
    "a.qnt.md",
  ] {
    assert_eq!(PathKind::of(path.as_bytes()), PathKind::Unrelated, "{path}");
  }
}

fn change() -> impl Strategy<Value = ChangedPath> {
  prop_oneof![
    1 => Just(ChangedPath::Infrastructure),
    1 => Just(ChangedPath::UnknownModel),
    4 => Just(ChangedPath::Unrelated),
    12 => (0_usize..9).prop_map(ChangedPath::Model),
  ]
}

fn ordered_imports() -> impl Strategy<Value = Vec<ModelImport>> {
  vec((0_usize..8, 0_usize..8), 0..16)
    .prop_map(|pairs| pairs.into_iter().filter(|(a, b)| a != b).map(|(a, b)| import(a.max(b), a.min(b))).collect())
}

/// Whether `from` reaches `to` over the imports, by a search that does not depend on their order.
fn reaches(imports: &[ModelImport], from: usize, to: usize) -> bool {
  let mut seen = vec![from];
  let mut next = 0;
  while let Some(model) = seen.get(next).copied() {
    for edge in imports.iter().filter(|edge| edge.importer == model) {
      if !seen.contains(&edge.imported) {
        seen.push(edge.imported);
      }
    }
    next += 1;
  }
  seen.contains(&to)
}

proptest! {
  #[test]
  fn narrows_only_when_everything_is_known(
    event in select(vec!["pull_request", "merge_group", "push", "schedule", "workflow_dispatch", "other"]),
    base in select(vec!["", "0000", "b3a75ed"]),
    is_commit in ANY,
    changed in prop::option::weighted(0.9, vec(change(), 0..6)),
    imports in prop::option::weighted(0.9, vec((0_usize..9, 0_usize..9).prop_map(|(a, b)| import(a, b)), 0..3)),
  ) {
    let known = ["pull_request", "merge_group"].contains(&event)
      && base == "b3a75ed"
      && is_commit
      && changed.as_ref().is_some_and(|changed| changed.iter().all(|change| match change {
        | ChangedPath::Infrastructure | ChangedPath::UnknownModel => false,
        | ChangedPath::Unrelated => true,
        | ChangedPath::Model(model) => *model < 8,
      }))
      && imports.as_ref().is_some_and(|all| all.iter().all(|edge| edge.imported < edge.importer && edge.importer < 8));
    let source = QuintBaseSource::of(event.as_bytes());
    let scope = decide(source, base.as_bytes(), is_commit, changed.as_deref(), imports.as_deref(), 8);
    prop_assert_eq!(scope == VerifyScope::Dependents, known);
  }

  #[test]
  fn selects_exactly_the_models_that_reach_a_changed_one(
    models in vec(0_usize..8, 0..4),
    imports in ordered_imports(),
  ) {
    let changed: Vec<_> = models.iter().copied().map(ChangedPath::Model).collect();
    let expected: Vec<_> =
      (0..8).map(|from| models.iter().any(|to| reaches(&imports, from, *to))).collect();
    let mut selected = marked(&changed, &imports, 8);
    prop_assert_eq!(&selected, &expected);
    // もう一度たどっても変わらない。
    mark_dependents(&changed, &imports, &mut selected);
    prop_assert_eq!(&selected, &expected);
  }

  #[test]
  fn more_changes_never_select_fewer_models(
    fewer in vec(change(), 0..4),
    added in vec(change(), 0..4),
    imports in ordered_imports(),
  ) {
    let more = [fewer.clone(), added].concat();
    let narrow = marked(&fewer, &imports, 8);
    let wide = marked(&more, &imports, 8);
    prop_assert!(narrow.iter().zip(&wide).all(|(narrow, wide)| !narrow || *wide));
  }

  #[test]
  fn everything_below_an_infrastructure_path_and_every_model_file_counts(
    root in select(INFRASTRUCTURE.to_vec()),
    name in "[a-z]{1,8}(/[a-z]{1,8}){0,2}",
  ) {
    let below = PathKind::of(format!("{root}/{name}").as_bytes());
    prop_assert_eq!(below, PathKind::Infrastructure);
    prop_assert_ne!(PathKind::of(format!("{name}.qnt").as_bytes()), PathKind::Unrelated);
  }
}
