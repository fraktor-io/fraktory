//! How a stage uses the LLM: the context that it receives and the reasoning that it asks for.
//!
//! [`FidelityMode`] is how faithfully the context is passed to the next stage, and [`ReasoningEffort`] is how much
//! reasoning to ask of the LLM. Each has its own parse error.

mod fidelity_mode;
mod parse_fidelity_mode_error;
mod parse_reasoning_effort_error;
mod reasoning_effort;

pub use fidelity_mode::FidelityMode;
pub use parse_fidelity_mode_error::ParseFidelityModeError;
pub use parse_reasoning_effort_error::ParseReasoningEffortError;
pub use reasoning_effort::ReasoningEffort;
