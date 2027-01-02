use serde::{Deserialize, Serialize};

/// A single check entry returned by `gh pr checks`.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CheckRecord {
  pub name: String,
  pub bucket: String,
}
