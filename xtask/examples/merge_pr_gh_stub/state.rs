//! Persistent state table for the Rust `gh` test stub (`merge-pr-gh-stub`).
//!
//! Shared by the stub example binary (`examples/merge_pr_gh_stub/main.rs`) and the integration test suite
//! (`tests/merge_pr.rs`) so both read and write the exact same typed schema without shell or `jq` glue.

use std::{collections::BTreeMap, fs, path::Path};

use serde::{Deserialize, Serialize};

/// Name of the JSON state file stored inside `GH_STUB_DIR`.
pub const STATE_FILE: &str = "state.json";

/// Name of the newline-delimited invocation log stored inside `GH_STUB_DIR`.
pub const CALLS_FILE: &str = "calls";

/// Full deterministic state of the stubbed GitHub repository.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct StubState {
  /// Mapping from git branch name to its open pull request number.
  pub branches: BTreeMap<String, u64>,
  /// Pull request records keyed by PR number.
  pub pull_requests: BTreeMap<u64, PullRequestRecord>,
  /// Checks reported by `gh pr checks`.
  pub checks: Vec<CheckRecord>,
  /// Comments keyed by PR number, or None when reading them fails.
  pub comments: Option<BTreeMap<u64, Vec<CommentRecord>>>,
  /// Check runs of every PR head, or None when reading them fails.
  pub check_runs: Option<Vec<CheckRunRecord>>,
  /// Epoch seconds at which every PR became ready for review, or None for a draft.
  pub ready_at: Option<u64>,
  /// Login of the authenticated user, or None when reading it fails.
  pub viewer: Option<String>,
  /// When true, posting a comment fails.
  pub comment_rejected: bool,
  /// Total review threads, or None when the GraphQL request fails.
  pub total_threads: Option<u64>,
  /// Count of unresolved review threads reported by GraphQL `reviewThreads`.
  pub unresolved_threads: u64,
  /// Whether the base branch has a merge queue enabled.
  pub merge_queue: bool,
  /// When true, GraphQL reports `isMergeQueueEnabled = false` even while `merge_queue` is true.
  pub merge_queue_hidden: bool,
  /// When true, `gh pr merge --auto` fails on a merge-queue base (`Pull request is in clean status`).
  pub auto_rejected: bool,
  /// Optional GraphQL error message returned by `enqueuePullRequest`.
  pub enqueue_reject: Option<String>,
  /// Optional `owner/name` repository enforced on `gh api` calls.
  pub expected_repository: Option<String>,
}

/// State of a single pull request in the stub table.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct PullRequestRecord {
  pub number: u64,
  pub head_ref_oid: String,
  /// Optional head SHA returned by GraphQL after `gh pr view` (simulates a concurrent push).
  pub graphql_head_ref_oid: Option<String>,
  pub state: String,
  pub merge_state_status: String,
  pub is_in_merge_queue: bool,
  pub auto_merge_enabled: bool,
}

/// A single check entry returned by `gh pr checks`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckRecord {
  pub name: String,
  pub bucket: String,
}

/// A comment on a pull request.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommentRecord {
  pub login: String,
  pub body: String,
}

/// A check run, as `xtask merge-pr` asks `jq` to print it.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckRunRecord {
  pub id: u64,
  pub app: String,
  pub status: String,
  pub conclusion: Option<String>,
  pub title: Option<String>,
  /// Epoch seconds.
  pub started: Option<u64>,
}

/// Loads `StubState` from `dir/state.json`.
pub fn load_state(dir: &Path) -> Result<StubState, String> {
  let path = dir.join(STATE_FILE);
  let text = fs::read_to_string(&path).map_err(|error| format!("failed to read {}: {error}", path.display()))?;
  serde_json::from_str(&text).map_err(|error| format!("failed to parse {}: {error}", path.display()))
}

/// Writes `StubState` atomically to `dir/state.json`.
pub fn save_state(dir: &Path, state: &StubState) -> Result<(), String> {
  let path = dir.join(STATE_FILE);
  let tmp = dir.join(format!("{STATE_FILE}.tmp.{}", std::process::id()));
  let text = serde_json::to_string_pretty(state).map_err(|error| format!("failed to serialize state: {error}"))?;
  fs::write(&tmp, text).map_err(|error| format!("failed to write {}: {error}", tmp.display()))?;
  fs::rename(&tmp, &path).map_err(|error| format!("failed to replace {}: {error}", path.display()))
}
