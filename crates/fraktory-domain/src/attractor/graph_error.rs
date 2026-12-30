use super::{Edge, NodeId};

/// Why nodes and edges do not form a [`Graph`](super::Graph).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GraphError {
  /// Two or more nodes have this identifier.
  DuplicateNode(NodeId),
  /// No node has the identifier that this edge leaves.
  MissingSource(Edge),
  /// No node has the identifier that this edge enters.
  MissingTarget(Edge),
}
