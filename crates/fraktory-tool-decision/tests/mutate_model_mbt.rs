//! Checks the rules of the reference model `models/tooling/mutate_model.qnt` against the decisions of the mutation
//! testing.
//!
//! - The verdict on a mutant and the controls of the self check: `judge`, `Verdict::rejected`, `Expectation::other_item`
//! - The replacement that must hit its source once: `Occurrence::of`
//! - The first divergence in the output of the model-based test: `MismatchAt::read`
//! - Whether CI runs the mutation testing: `changes::decide`, `any_relevant`

use core::ops::Range;

use fraktory_tool_decision::mutate_model::{
  changes::{self, any_relevant, Need, Observations, Reason, Step},
  judge,
  shard::{effective_shard_count, mutate_model_gate_passes, next_item_in_shard, shard_for_item},
  Expectation, ItemAt, Mbt, MbtVerdict, Mismatch, MismatchAt, Occurrence,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step as QuintStep};
use serde::Deserialize;

/// The names of the definition in the model, in the order of `INVARIANTS`, `ITEMS`, and `ACTIONS`.
const INVARIANTS: [&str; 3] = ["invA", "invB", "invC"];
const ITEMS: [&str; 3] = ["fieldA", "fieldB", "parse"];
const ACTIONS: [&str; 3] = ["init", "actA", "actB"];
const PARSE: usize = 2;

/// The model state that the driver reproduces. The model also holds the inputs of the last decisions (`declared`,
/// `changes_event`, ...) for its invariants; they are not compared.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct MutateModelState {
  invariants_match: bool,
  mbt_verdict: String,
  rejected: bool,
  control_item_rejected: bool,
  control_parse_rejected: bool,
  control_drop_rejected: bool,
  replace_count: i64,
  replace_ok: bool,
  replace_empty: bool,
  mismatch_found: bool,
  mismatch_action: String,
  mismatch_item: String,
  workflow_selected: bool,
  changes_run: bool,
  changes_reason: String,
  shard_effective: i64,
  shard_assignments: Vec<i64>,
  shard_zero_items: Vec<i64>,
  shard_gate_passes: bool,
}

#[derive(Default)]
struct MutateModelDriver {
  invariants_match: bool,
  mbt_verdict: String,
  rejected: bool,
  control_item_rejected: bool,
  control_parse_rejected: bool,
  control_drop_rejected: bool,
  replace_count: i64,
  replace_ok: bool,
  replace_empty: bool,
  mismatch_found: bool,
  mismatch_action: String,
  mismatch_item: String,
  workflow_selected: bool,
  changes_run: bool,
  changes_reason: String,
  shard_effective: i64,
  shard_assignments: Vec<i64>,
  shard_zero_items: Vec<i64>,
  shard_gate_passes: bool,
}

impl State<MutateModelDriver> for MutateModelState {
  fn from_driver(driver: &MutateModelDriver) -> Result<Self> {
    Ok(Self {
      invariants_match: driver.invariants_match,
      mbt_verdict: driver.mbt_verdict.clone(),
      rejected: driver.rejected,
      control_item_rejected: driver.control_item_rejected,
      control_parse_rejected: driver.control_parse_rejected,
      control_drop_rejected: driver.control_drop_rejected,
      replace_count: driver.replace_count,
      replace_ok: driver.replace_ok,
      replace_empty: driver.replace_empty,
      mismatch_found: driver.mismatch_found,
      mismatch_action: driver.mismatch_action.clone(),
      mismatch_item: driver.mismatch_item.clone(),
      workflow_selected: driver.workflow_selected,
      changes_run: driver.changes_run,
      changes_reason: driver.changes_reason.clone(),
      shard_effective: driver.shard_effective,
      shard_assignments: driver.shard_assignments.clone(),
      shard_zero_items: driver.shard_zero_items.clone(),
      shard_gate_passes: driver.shard_gate_passes,
    })
  }
}

fn index_of(names: &[&str], name: &str) -> Option<usize> {
  names.iter().position(|candidate| *candidate == name)
}

fn declared_index(names: &[&str], name: &str) -> Result<usize> {
  index_of(names, name).ok_or_else(|| {
    anyhow::anyhow!("driver parse failed: action=judgeMutant the model declared {name:?}, which is not in {names:?}")
  })
}

/// How many times each invariant occurs in `names`, in the order of [`INVARIANTS`].
fn counts(names: &[String]) -> Result<Vec<u32>> {
  let mut counts = vec![0; INVARIANTS.len()];
  for name in names {
    counts[declared_index(&INVARIANTS, name)?] += 1;
  }
  Ok(counts)
}

const fn verdict_name(verdict: MbtVerdict) -> &'static str {
  match verdict {
    | MbtVerdict::Matched => "Matched",
    | MbtVerdict::Passed => "Passed",
    | MbtVerdict::Unreadable => "Unreadable",
    | MbtVerdict::Differs => "Differs",
  }
}

const fn reason_name(reason: Reason) -> &'static str {
  match reason {
    | Reason::EventAlwaysRuns => "EventAlwaysRuns",
    | Reason::NoBase => "NoBase",
    | Reason::Changed => "Changed",
    | Reason::Unchanged => "Unchanged",
  }
}

/// The judgement that the model picked: the declaration and the observation of one mutant.
struct Judged {
  declared: Vec<String>,
  violated: Vec<String>,
  expect_action: String,
  expect_item: String,
  kind: String,
  action: String,
  item: String,
}

impl MutateModelDriver {
  fn judge_mutant(&mut self, judged: &Judged) -> Result {
    let declared = counts(&judged.declared)?;
    let violated = counts(&judged.violated)?;
    let expectation = Expectation {
      action: declared_index(&ACTIONS, &judged.expect_action)?,
      item: declared_index(&ITEMS, &judged.expect_item)?,
    };
    let mbt = match judged.kind.as_str() {
      | "passed" => Mbt::Passed,
      | "unreadable" => Mbt::Unreadable,
      | "diverged" => {
        Mbt::Diverged(Mismatch { action: index_of(&ACTIONS, &judged.action), item: index_of(&ITEMS, &judged.item) })
      },
      | other => return Err(anyhow::anyhow!("driver parse failed: action=judgeMutant unknown kind {other:?}")),
    };
    let verdict = judge(&violated, &declared, mbt, expectation);
    self.invariants_match = verdict.invariants_match;
    self.mbt_verdict = verdict_name(verdict.mbt).to_owned();
    self.rejected = verdict.rejected();
    self.control_item_rejected = judge(&violated, &declared, mbt, expectation.other_item()).rejected();
    self.control_parse_rejected =
      expectation.item == PARSE && judge(&violated, &declared, mbt, Expectation { item: 0, ..expectation }).rejected();
    self.control_drop_rejected = match judged.declared.split_first() {
      | Some((_, rest)) => judge(&violated, &counts(rest)?, mbt, expectation).rejected(),
      | None => false,
    };
    Ok(())
  }

  fn check_replacement(&mut self, source: &str, from: &str) -> Result {
    let occurrence = Occurrence::of(source.as_bytes(), from.as_bytes());
    self.replace_empty = occurrence == Occurrence::EmptyNeedle;
    self.replace_ok = matches!(occurrence, Occurrence::Once(_));
    self.replace_count = match occurrence {
      | Occurrence::EmptyNeedle => 0,
      | Occurrence::Once(_) => 1,
      | Occurrence::Times(count) => i64::try_from(count)?,
    };
    Ok(())
  }

  fn read_output(&mut self, lines: &[String]) -> Result {
    let output = lines.join("\n");
    let text = |range: Range<usize>| output.get(range).map(str::to_owned);
    match MismatchAt::read(output.as_bytes()) {
      | None => {
        self.mismatch_found = false;
        self.mismatch_action = String::new();
        self.mismatch_item = String::new();
      },
      | Some(mismatch) => {
        self.mismatch_found = true;
        self.mismatch_action =
          text(mismatch.action.range()).ok_or_else(|| anyhow::anyhow!("the action is not text of the output"))?;
        self.mismatch_item = match mismatch.item {
          | ItemAt::Parse => "parse".to_owned(),
          | ItemAt::Field(span) => {
            text(span.range()).ok_or_else(|| anyhow::anyhow!("the field is not text of the output"))?
          },
        };
      },
    }
    Ok(())
  }

  fn decide_changes(&mut self, event: &str, base: &str, base_is_commit: bool, changed: &[String]) -> Result {
    let targets = [
      "models/attractor/value_rules.qnt",
      "crates/fraktory-domain/src/attractor",
      "crates/fraktory-domain/src/attractor.rs",
      "crates/fraktory-tool-decision/src/mutate_model",
    ]
    .join("\0");
    let listing: Vec<u8> = changed.iter().flat_map(|path| path.bytes().chain([0])).collect();
    let mut observations = Observations::NONE;
    // 観測の項目は2つなので、それより多く求められたら判断が止まっていない。
    for _ in 0..4 {
      match changes::decide(event.as_bytes(), base.as_bytes(), &observations) {
        | Step::Finish(reason) => {
          self.workflow_selected = match reason {
            | Reason::EventAlwaysRuns | Reason::NoBase => true,
            | Reason::Changed | Reason::Unchanged => {
              any_relevant(&listing, b"crates/fraktory-tool-decision/src/workflow")
            },
          };
          self.changes_run = reason.runs();
          self.changes_reason = reason_name(reason).to_owned();
          return Ok(());
        },
        | Step::Observe(Need::BaseIsCommit) => observations.base_is_commit = Some(base_is_commit),
        | Step::Observe(Need::RelevantChange) => {
          observations.relevant_change = Some(any_relevant(&listing, targets.as_bytes()))
        },
      }
    }
    Err(anyhow::anyhow!("decide did not finish for {event:?} {base:?}"))
  }

  fn decide_shard(&mut self, weights: &[i64], requested: i64) -> Result {
    let mut weights_u64 = Vec::with_capacity(weights.len());
    for &w in weights {
      weights_u64.push(u64::try_from(w)?);
    }
    let requested_usize = usize::try_from(requested)?;
    let eff = effective_shard_count(weights_u64.len(), requested_usize);
    self.shard_effective = i64::try_from(eff)?;
    if eff == 0 {
      self.shard_assignments.clear();
      self.shard_zero_items.clear();
    } else {
      let mut assigned = Vec::with_capacity(weights_u64.len());
      for i in 0..weights_u64.len() {
        let s = shard_for_item(&weights_u64, requested_usize, i)
          .ok_or_else(|| anyhow::anyhow!("shard_for_item returned None for item {i}"))?;
        assigned.push(i64::try_from(s)?);
      }
      self.shard_assignments = assigned;
      let mut zero_items = Vec::new();
      let mut cursor = 0;
      while let Some(idx) = next_item_in_shard(&weights_u64, requested_usize, 0, cursor) {
        zero_items.push(i64::try_from(idx)?);
        cursor = idx + 1;
      }
      self.shard_zero_items = zero_items;
    }
    Ok(())
  }

  fn decide_shard_gate(&mut self, plan_result: &str, shard_count: i64, shards_result: &str) -> Result {
    let count = usize::try_from(shard_count)?;
    self.shard_gate_passes = mutate_model_gate_passes(plan_result.as_bytes(), count, shards_result.as_bytes());
    Ok(())
  }
}

impl Driver for MutateModelDriver {
  type State = MutateModelState;

  fn step(&mut self, step: &QuintStep) -> Result {
    switch!(step {
      init => *self = Self { workflow_selected: true, changes_run: true, ..Self::default() },
      judgeMutant(
        declared_list: Vec<String>,
        expect_action_pick: String,
        expect_item_pick: String,
        violated_pick: Vec<String>,
        kind: String,
        action_pick: String,
        item_pick: String
      ) => {
        let judged = Judged {
          declared: declared_list,
          violated: violated_pick,
          expect_action: expect_action_pick,
          expect_item: expect_item_pick,
          kind,
          action: action_pick,
          item: item_pick,
        };
        self.judge_mutant(&judged)?;
      },
      checkReplacement(source: String, from: String) => self.check_replacement(&source, &from)?,
      readOutput(output: Vec<String>) => self.read_output(&output)?,
      decideChanges(event: String, base: String, base_is_commit: bool, changed: Vec<String>) => {
        self.decide_changes(&event, &base, base_is_commit, &changed)?;
      },
      decideShard(weights: Vec<i64>, requested: i64) => {
        self.decide_shard(&weights, requested)?;
      },
      decideShardGate(plan_result: String, shard_count: i64, shards_result: String) => {
        self.decide_shard_gate(&plan_result, shard_count, &shards_result)?;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/mutate_model.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn mutate_model_matches_model() -> impl Driver {
  MutateModelDriver::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/mutate_model.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn mutate_model_matches_model_with_random_seed() -> impl Driver {
  MutateModelDriver::default()
}
