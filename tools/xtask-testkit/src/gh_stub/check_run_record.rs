use serde::{Deserialize, Serialize};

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
