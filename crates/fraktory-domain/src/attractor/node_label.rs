use alloc::string::String;
use core::fmt;

use super::ParseNodeLabelError;

/// The label of a node: the name shown for it (specification section 2.6). It is never empty.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NodeLabel(String);

impl NodeLabel {
  /// Gets a label. The only restriction is that it is not empty.
  ///
  /// # Errors
  ///
  /// Returns [`ParseNodeLabelError::Empty`] for an empty string.
  pub fn parse(text: &str) -> Result<Self, ParseNodeLabelError> {
    if text.is_empty() {
      return Err(ParseNodeLabelError::Empty);
    }
    Ok(Self(String::from(text)))
  }

  /// Returns the label as a string slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for NodeLabel {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}
