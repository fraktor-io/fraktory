//! Checks the rules of the reference model `models/tooling/mutate_model_shard.qnt` against the decisions of the dynamic
//! sharding of the mutation testing.
//!
//! - The weighted LPT assignment and the order inside a shard: `effective_shard_count`, `shard_for_item`,
//!   `next_item_in_shard`
//! - The anti-skip gate: `mutate_model_gate_passes`

use fraktory_tool_decision::mutate_model::shard::{
  effective_shard_count, mutate_model_gate_passes, next_item_in_shard, shard_for_item,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// The model state that the driver reproduces. The model also holds the inputs of the last decisions (`shard_weights`,
/// `shard_plan_result`, ...) for its invariants; they are not compared.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct MutateModelShardState {
  shard_effective: i64,
  shard_assignments: Vec<i64>,
  shard_zero_items: Vec<i64>,
  shard_gate_passes: bool,
}

#[derive(Default)]
struct MutateModelShardDriver {
  shard_effective: i64,
  shard_assignments: Vec<i64>,
  shard_zero_items: Vec<i64>,
  shard_gate_passes: bool,
}

impl State<MutateModelShardDriver> for MutateModelShardState {
  fn from_driver(driver: &MutateModelShardDriver) -> Result<Self> {
    Ok(Self {
      shard_effective: driver.shard_effective,
      shard_assignments: driver.shard_assignments.clone(),
      shard_zero_items: driver.shard_zero_items.clone(),
      shard_gate_passes: driver.shard_gate_passes,
    })
  }
}

/// The value of the model as an unsigned integer. The mark in the error is what `MismatchAt::read` reads as `parse`.
fn unsigned<T: TryFrom<i64>>(action: &str, value: i64) -> Result<T> {
  T::try_from(value).map_err(|_| anyhow::anyhow!("driver parse failed: action={action} {value} is out of range"))
}

impl MutateModelShardDriver {
  fn decide_shard(&mut self, weights: &[i64], requested: i64) -> Result {
    let weights: Vec<u64> = weights.iter().map(|&weight| unsigned("decideShard", weight)).collect::<Result<_>>()?;
    let requested: usize = unsigned("decideShard", requested)?;
    let effective = effective_shard_count(weights.len(), requested);
    self.shard_effective = i64::try_from(effective)?;
    self.shard_assignments.clear();
    self.shard_zero_items.clear();
    if effective == 0 {
      return Ok(());
    }
    for item in 0..weights.len() {
      let shard = shard_for_item(&weights, requested, item)
        .ok_or_else(|| anyhow::anyhow!("shard_for_item returned None for item {item}"))?;
      self.shard_assignments.push(i64::try_from(shard)?);
    }
    let mut cursor = 0;
    while let Some(item) = next_item_in_shard(&weights, requested, 0, cursor) {
      self.shard_zero_items.push(i64::try_from(item)?);
      cursor = item + 1;
    }
    Ok(())
  }

  fn decide_shard_gate(&mut self, plan_result: &str, shard_count: i64, shards_result: &str) -> Result {
    let shard_count = unsigned("decideShardGate", shard_count)?;
    self.shard_gate_passes = mutate_model_gate_passes(plan_result.as_bytes(), shard_count, shards_result.as_bytes());
    Ok(())
  }
}

impl Driver for MutateModelShardDriver {
  type State = MutateModelShardState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::default(),
      decideShard(weights: Vec<i64>, requested: i64) => self.decide_shard(&weights, requested)?,
      decideShardGate(plan_result: String, shard_count: i64, shards_result: String) => {
        self.decide_shard_gate(&plan_result, shard_count, &shards_result)?;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/mutate_model_shard.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn mutate_model_shard_matches_model() -> impl Driver {
  MutateModelShardDriver::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/mutate_model_shard.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn mutate_model_shard_matches_model_with_random_seed() -> impl Driver {
  MutateModelShardDriver::default()
}
