//! Checks the rules of the reference model `models/tooling/quint_changes.qnt` against
//! `fraktory_tool_decision::workflow::quint_changes`.

use std::{collections::BTreeSet, fmt};

use anyhow::bail;
use fraktory_tool_decision::workflow::quint_changes::{
  decide, mark_dependents, ChangedPath, FullRunReason, ModelImport, QuintBaseSource, VerifyScope,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

const COUNT: usize = 4;

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct Changes {
  known: bool,
  infrastructure: bool,
  unknown_model: bool,
  models: BTreeSet<usize>,
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
struct Edge {
  importer: usize,
  imported: usize,
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct Imports {
  known: bool,
  edges: BTreeSet<Edge>,
}

#[derive(Clone, Default, Deserialize, PartialEq, Eq)]
struct Outcome {
  scope: String,
  reason: String,
  selected: BTreeSet<usize>,
}

/// Keeps `{:#?}` on one line, so that a difference shows the name of the state field and not of a field in it.
impl fmt::Debug for Outcome {
  fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(formatter, "{}({}) {:?}", self.scope, self.reason, self.selected)
  }
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct QuintChangesState {
  run_event: String,
  run_base: String,
  run_is_commit: bool,
  run_changes: Changes,
  run_imports: Imports,
  outcome: Outcome,
}

impl State<QuintChangesState> for QuintChangesState {
  fn from_driver(driver: &QuintChangesState) -> Result<Self> {
    Ok(driver.clone())
  }
}

fn base_text(base: &str) -> Result<&'static str> {
  Ok(match base {
    | "sha" => "b3a75edc16be87378c7caceb4df2a4f454d2620a",
    | "empty" => "",
    | "zeros" => "0000000000000000000000000000000000000000",
    | other => bail!("driver parse failed: action=decideIncomparable unknown base {other}"),
  })
}

fn reason_name(reason: FullRunReason) -> &'static str {
  match reason {
    | FullRunReason::EventAlwaysRuns => "EventAlwaysRuns",
    | FullRunReason::NoBase => "NoBase",
    | FullRunReason::ChangesUnknown => "ChangesUnknown",
    | FullRunReason::InfrastructureChanged => "InfrastructureChanged",
    | FullRunReason::UnknownModelChanged => "UnknownModelChanged",
    | FullRunReason::ImportsUnknown => "ImportsUnknown",
  }
}

fn outcome(event: &str, base: &str, is_commit: bool, changes: &Changes, imports: &Imports) -> Result<Outcome> {
  let mut changed = vec![ChangedPath::Unrelated];
  if changes.infrastructure {
    changed.push(ChangedPath::Infrastructure);
  }
  if changes.unknown_model {
    changed.push(ChangedPath::UnknownModel);
  }
  changed.extend(changes.models.iter().copied().map(ChangedPath::Model));
  let edges: Vec<_> =
    imports.edges.iter().map(|edge| ModelImport { importer: edge.importer, imported: edge.imported }).collect();
  let scope = decide(
    QuintBaseSource::of(event.as_bytes()),
    base_text(base)?.as_bytes(),
    is_commit,
    changes.known.then_some(changed.as_slice()),
    imports.known.then_some(edges.as_slice()),
    COUNT,
  );
  Ok(match scope {
    | VerifyScope::Full(reason) => {
      Outcome { scope: "Full".to_owned(), reason: reason_name(reason).to_owned(), selected: BTreeSet::new() }
    },
    | VerifyScope::Dependents => {
      let mut selected = [false; COUNT];
      mark_dependents(&changed, &edges, &mut selected);
      Outcome {
        scope: "Dependents".to_owned(),
        reason: String::new(),
        selected: (0..COUNT).filter(|model| selected[*model]).collect(),
      }
    },
  })
}

impl QuintChangesState {
  fn decide_with(
    &mut self,
    event: String,
    base: &str,
    is_commit: bool,
    changes: Changes,
    imports: Imports,
  ) -> Result<()> {
    self.outcome = outcome(&event, base, is_commit, &changes, &imports)?;
    self.run_event = event;
    self.run_base = base.to_owned();
    self.run_is_commit = is_commit;
    self.run_changes = changes;
    self.run_imports = imports;
    Ok(())
  }
}

impl Driver for QuintChangesState {
  type State = Self;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::default(),
      decideIncomparable(
        event: String,
        base: String,
        is_commit: bool,
        changes_known: bool,
        infrastructure: bool,
        unknown_model: bool,
        models: BTreeSet<usize>,
        imports_known: bool,
        edges: BTreeSet<Edge>
      ) => self.decide_with(
        event,
        &base,
        is_commit,
        Changes { known: changes_known, infrastructure, unknown_model, models },
        Imports { known: imports_known, edges },
      )?,
      decideComparable(
        event: String,
        anomaly: String,
        several: bool,
        others: BTreeSet<String>,
        misplaced: Edge
      ) => {
        let has = |name: &str| anomaly == name || (several && others.contains(name));
        let mut models = BTreeSet::from([0]);
        if has("out_of_range") {
          models.insert(COUNT);
        }
        let mut edges = BTreeSet::from([Edge { importer: 1, imported: 0 }]);
        if has("order") {
          edges.insert(misplaced);
        }
        self.decide_with(
          event,
          "sha",
          true,
          Changes {
            known: !has("changes"),
            infrastructure: has("infrastructure"),
            unknown_model: has("unknown_model"),
            models,
          },
          Imports { known: !has("imports"), edges },
        )?;
      },
      selectModels(event: String, models: BTreeSet<usize>, edges: BTreeSet<Edge>) => self.decide_with(
        event,
        "sha",
        true,
        Changes { known: true, infrastructure: false, unknown_model: false, models },
        Imports { known: true, edges },
      )?,
    })
  }
}

#[quint_run(spec = "../../models/tooling/quint_changes.qnt", max_samples = 64, max_steps = 32, seed = "42")]
fn quint_changes_matches_model() -> impl Driver {
  QuintChangesState::default()
}

#[quint_run(spec = "../../models/tooling/quint_changes.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn quint_changes_matches_model_with_random_seed() -> impl Driver {
  QuintChangesState::default()
}
