//! How a stage runs: the outcome that it reports and the time that it may take.
//!
//! [`StageStatus`] is the outcome status of a run, and [`Timeout`] is the length of time that limits it. Each has its
//! own parse error.

mod parse_stage_status_error;
mod parse_timeout_error;
mod stage_status;
mod timeout;

pub use parse_stage_status_error::ParseStageStatusError;
pub use parse_timeout_error::ParseTimeoutError;
pub use stage_status::StageStatus;
pub use timeout::Timeout;
