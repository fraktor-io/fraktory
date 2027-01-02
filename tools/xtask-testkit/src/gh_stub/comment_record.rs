use serde::{Deserialize, Serialize};

/// A comment on a pull request.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CommentRecord {
  pub login: String,
  pub body: String,
}
