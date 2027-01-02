//! Persistent state table for the Rust `gh` test stub (`merge-pr-gh-stub`).
//!
//! Shared by the stub example binary (`xtask/examples/merge_pr_gh_stub/main.rs`) and the integration test suite
//! (`xtask/tests/merge_pr.rs`) so both read and write the exact same typed schema without shell or `jq` glue.

mod check_record;
mod check_run_record;
mod comment_record;
mod pull_request_record;
mod stub_state;

pub use check_record::CheckRecord;
pub use check_run_record::CheckRunRecord;
pub use comment_record::CommentRecord;
pub use pull_request_record::PullRequestRecord;
pub use stub_state::{load_state, save_state, StubState, CALLS_FILE, STATE_FILE};
