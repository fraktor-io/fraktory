//! Pure decision logic for checking trace-order uniqueness of `.qnt` model mutants.
//!
//! Each single-trace model-based test replay is classified with [`super::judge`] (reusing the existing mutant verdict
//! logic without changing `models/tooling/mutate_model.qnt`). This submodule aggregates the per-trace verdicts for one
//! mutant and decides whether the mutant is uniquely rejected regardless of filesystem trace-reading order.
//! The reference model is `models/tooling/mutate_model_trace_order.qnt`.

mod decide;
mod trace_order_input;
mod trace_order_verdict;

pub use decide::aggregate_counts;
pub use decide::decide;
pub use decide::decide_verdicts;
pub use trace_order_input::TraceOrderInput;
pub use trace_order_verdict::TraceOrderVerdict;
