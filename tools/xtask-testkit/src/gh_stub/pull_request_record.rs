use serde::{Deserialize, Serialize};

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
