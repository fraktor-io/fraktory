use alloc::vec::Vec;

use super::{ParsedNode, ReadError};
use crate::{build::build, parser::statements};

/// The nodes that a DOT file states, before they are checked as a [`Graph`](fraktory_domain::attractor::Graph).
///
/// It keeps what the file says. Two nodes can have the same identifier.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedGraph {
  nodes: Vec<ParsedNode>,
}

impl ParsedGraph {
  /// Reads a file that holds one `digraph`.
  ///
  /// # Errors
  ///
  /// Returns the first problem. Within one statement, a syntax error comes before a problem of an attribute.
  pub fn parse(source: &[u8]) -> Result<Self, ReadError> {
    let (read, syntax_error) = statements(source);
    let nodes = build(read)?;
    match syntax_error {
      | Some(error) => Err(error),
      | None => Ok(Self { nodes }),
    }
  }

  /// The nodes, in the order of the file.
  #[must_use]
  pub fn nodes(&self) -> &[ParsedNode] {
    &self.nodes
  }
}
