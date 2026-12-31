//! Checks the rules of the reference model `models/tooling/mutate_model_trace_order.qnt` against the decisions of
//! trace-order uniqueness aggregation (`crates/fraktory-tool-decision/src/mutate_model/trace_order`).

use fraktory_tool_decision::mutate_model::{
  trace_order::{decide, decide_verdicts, TraceOrderInput, TraceOrderVerdict},
  MbtVerdict,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// The model state that the driver reproduces. The model also holds the inputs of the last decision for its
/// invariants; they are not compared.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct MutateModelTraceOrderState {
  verdict: String,
  is_unique: bool,
  list_verdict: String,
  list_is_unique: bool,
}

struct MutateModelTraceOrderDriver {
  verdict: String,
  is_unique: bool,
  list_verdict: String,
  list_is_unique: bool,
}

impl Default for MutateModelTraceOrderDriver {
  fn default() -> Self {
    Self {
      verdict: "UnmutatedFailed".to_owned(),
      is_unique: false,
      list_verdict: "UnmutatedFailed".to_owned(),
      list_is_unique: false,
    }
  }
}

impl State<MutateModelTraceOrderDriver> for MutateModelTraceOrderState {
  fn from_driver(driver: &MutateModelTraceOrderDriver) -> Result<Self> {
    Ok(Self {
      verdict: driver.verdict.clone(),
      is_unique: driver.is_unique,
      list_verdict: driver.list_verdict.clone(),
      list_is_unique: driver.list_is_unique,
    })
  }
}

fn unsigned<T: TryFrom<i64>>(action: &str, value: i64) -> Result<T> {
  T::try_from(value).map_err(|_| anyhow::anyhow!("driver parse failed: action={action} {value} is out of range"))
}

fn parse_mbt_verdict(action: &str, raw: &str) -> Result<MbtVerdict> {
  match raw {
    | "Passed" => Ok(MbtVerdict::Passed),
    | "Matched" => Ok(MbtVerdict::Matched),
    | "Differs" => Ok(MbtVerdict::Differs),
    | "Unreadable" => Ok(MbtVerdict::Unreadable),
    | other => Err(anyhow::anyhow!("driver parse failed: action={action} unknown verdict {other:?}")),
  }
}

const fn verdict_name(verdict: TraceOrderVerdict) -> &'static str {
  match verdict {
    | TraceOrderVerdict::Unique => "Unique",
    | TraceOrderVerdict::UnmutatedFailed => "UnmutatedFailed",
    | TraceOrderVerdict::NoTraces => "NoTraces",
    | TraceOrderVerdict::CountMismatch => "CountMismatch",
    | TraceOrderVerdict::NoMatchedTrace => "NoMatchedTrace",
    | TraceOrderVerdict::AmbiguousDivergence => "AmbiguousDivergence",
    | TraceOrderVerdict::UnreadableTrace => "UnreadableTrace",
  }
}

impl MutateModelTraceOrderDriver {
  #[allow(clippy::too_many_arguments)]
  fn decide_trace_order(
    &mut self,
    u_ok: bool,
    passed: i64,
    matched: i64,
    differs: i64,
    unreadable: i64,
    aligned: bool,
    raw_total: i64,
  ) -> Result {
    let raw_total: u32 = unsigned("decideTraceOrder", raw_total)?;
    let passed: u32 = unsigned("decideTraceOrder", passed)?;
    let matched: u32 = unsigned("decideTraceOrder", matched)?;
    let differs: u32 = unsigned("decideTraceOrder", differs)?;
    let unreadable: u32 = unsigned("decideTraceOrder", unreadable)?;
    let total = if aligned { passed + matched + differs + unreadable } else { raw_total };
    let verdict = decide(TraceOrderInput::new(u_ok, total, passed, matched, differs, unreadable));
    self.verdict = verdict_name(verdict).to_owned();
    self.is_unique = verdict.is_unique();
    Ok(())
  }

  fn decide_verdict_list(&mut self, u_ok: bool, verdicts: &[String]) -> Result {
    let parsed: Vec<MbtVerdict> =
      verdicts.iter().map(|raw| parse_mbt_verdict("decideVerdictList", raw)).collect::<Result<_>>()?;
    let verdict = decide_verdicts(u_ok, &parsed);
    self.list_verdict = verdict_name(verdict).to_owned();
    self.list_is_unique = verdict.is_unique();
    Ok(())
  }
}

impl Driver for MutateModelTraceOrderDriver {
  type State = MutateModelTraceOrderState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::default(),
      decideTraceOrder(
        u_ok: bool,
        passed: i64,
        matched: i64,
        differs: i64,
        unreadable: i64,
        aligned: bool,
        raw_total: i64
      ) => self.decide_trace_order(u_ok, passed, matched, differs, unreadable, aligned, raw_total)?,
      decideVerdictList(u_ok: bool, verdicts: Vec<String>) => self.decide_verdict_list(u_ok, &verdicts)?,
    })
  }
}

#[quint_run(spec = "../../models/tooling/mutate_model_trace_order.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn mutate_model_trace_order_matches_model() -> impl Driver {
  MutateModelTraceOrderDriver::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/mutate_model_trace_order.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn mutate_model_trace_order_matches_model_with_random_seed() -> impl Driver {
  MutateModelTraceOrderDriver::default()
}
