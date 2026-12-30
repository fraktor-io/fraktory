use alloc::vec::Vec;

use super::{ParsedEdge, ParsedNode, ReadError};
use crate::{build::build, parser::statements};

/// The nodes and edges that a DOT file states, before they are checked as a
/// [`Graph`](fraktory_domain::attractor::Graph).
///
/// It keeps what the file says. Two nodes can have the same identifier, and an edge can name a node that the file does
/// not state.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedGraph {
  nodes: Vec<ParsedNode>,
  edges: Vec<ParsedEdge>,
}

impl ParsedGraph {
  pub(crate) const fn new(nodes: Vec<ParsedNode>, edges: Vec<ParsedEdge>) -> Self {
    Self { nodes, edges }
  }

  /// Reads a file that holds one `digraph`.
  ///
  /// # Errors
  ///
  /// Returns the first problem. Within one statement, a syntax error comes before a problem of an attribute.
  pub fn parse(source: &[u8]) -> Result<Self, ReadError> {
    let (read, syntax_error) = statements(source);
    let graph = build(read)?;
    match syntax_error {
      | Some(error) => Err(error),
      | None => Ok(graph),
    }
  }

  /// The nodes, in the order of the file.
  #[must_use]
  pub fn nodes(&self) -> &[ParsedNode] {
    &self.nodes
  }

  /// The edges, in the order of the file.
  #[must_use]
  pub fn edges(&self) -> &[ParsedEdge] {
    &self.edges
  }
}
