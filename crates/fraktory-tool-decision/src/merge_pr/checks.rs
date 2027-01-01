//! The checks that the merge step reads from GitHub.
//!
//! [`CheckState::of`] summarises the [`Bucket`]s that `gh pr checks` reports for a [`RequiredCheck`], and
//! [`RequiredChecks`] holds the results. [`CheckRunStatus`] and [`CheckRunConclusion`] are the fields of a single
//! check run.

mod bucket;
mod check_run_conclusion;
mod check_run_status;
mod check_state;
mod required_check;
mod required_checks;

pub use bucket::Bucket;
pub use check_run_conclusion::CheckRunConclusion;
pub use check_run_status::CheckRunStatus;
pub use check_state::CheckState;
pub use required_check::RequiredCheck;
pub use required_checks::RequiredChecks;
