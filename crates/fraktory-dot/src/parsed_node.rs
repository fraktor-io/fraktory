use fraktory_domain::attractor::Node;

/// A node and the line where the file states it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedNode {
  node: Node,
  line: usize,
}

impl ParsedNode {
  pub(crate) const fn new(node: Node, line: usize) -> Self {
    Self { node, line }
  }

  /// The node.
  #[must_use]
  pub const fn node(&self) -> &Node {
    &self.node
  }

  /// The line of the identifier, counted from 1.
  #[must_use]
  pub const fn line(&self) -> usize {
    self.line
  }
}
