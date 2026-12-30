use alloc::string::String;
use core::fmt;

use super::ParseEdgeLabelError;

/// The label of an edge, which also selects the next node (specification section 2.7). It is never empty.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EdgeLabel(String);

impl EdgeLabel {
  /// Gets a label. The only restriction is that it is not empty.
  ///
  /// # Errors
  ///
  /// Returns [`ParseEdgeLabelError::Empty`] for an empty string.
  pub fn parse(text: &str) -> Result<Self, ParseEdgeLabelError> {
    if text.is_empty() {
      return Err(ParseEdgeLabelError::Empty);
    }
    Ok(Self(String::from(text)))
  }

  /// Returns the label as a string slice.
  #[must_use]
  pub fn as_str(&self) -> &str {
    &self.0
  }
}

impl fmt::Display for EdgeLabel {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(self.as_str())
  }
}
