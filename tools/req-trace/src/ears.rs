//! Thin formatting wrapper around `fraktory_tool_decision::req_trace` EARS checks.

mod form_problem;
mod parse;

pub use form_problem::FormProblem;
pub use parse::{check, parse_ears_type};
