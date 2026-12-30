use fraktory_domain::attractor::Edge;

/// An edge and the line where the file states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedEdge {
  edge: Edge,
  line: usize,
}

impl ParsedEdge {
  pub(crate) const fn new(edge: Edge, line: usize) -> Self {
    Self { edge, line }
  }

  /// The edge.
  #[must_use]
  pub const fn edge(&self) -> &Edge {
    &self.edge
  }

  /// The line of the identifier that the edge leaves, counted from 1.
  #[must_use]
  pub const fn line(&self) -> usize {
    self.line
  }
}
