use alloc::vec::Vec;

use super::{Edge, GraphError, Node, NodeId};

/// The nodes and edges of a workflow. Node identifiers are distinct, and both ends of every edge are nodes of the graph.
///
/// Parallel edges, self-loops, cycles, and a graph without nodes are valid. Whether the graph has a start node and an
/// exit node is a condition for running a workflow, not for being a graph.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
  nodes: Vec<Node>,
  edges: Vec<Edge>,
}

impl Graph {
  /// Creates a graph that keeps the nodes and the edges in the given order.
  ///
  /// # Errors
  ///
  /// Returns every reason why the lists do not form a graph. First comes one [`GraphError::DuplicateNode`] per repeated
  /// identifier, in the order in which the second nodes appear. Then, for each edge in the given order, come
  /// [`GraphError::MissingSource`] and [`GraphError::MissingTarget`].
  pub fn new(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<Self, Vec<GraphError>> {
    let mut errors = Vec::new();
    for (index, node) in nodes.iter().enumerate() {
      if occurrences(&nodes[..index], node.id()) == 1 {
        errors.push(GraphError::DuplicateNode(node.id().clone()));
      }
    }
    for edge in edges.iter() {
      if occurrences(&nodes, edge.from()) == 0 {
        errors.push(GraphError::MissingSource(edge.clone()));
      }
      if occurrences(&nodes, edge.to()) == 0 {
        errors.push(GraphError::MissingTarget(edge.clone()));
      }
    }
    if errors.is_empty() {
      Ok(Self { nodes, edges })
    } else {
      Err(errors)
    }
  }

  /// The nodes, in the order given to [`Graph::new`].
  #[must_use]
  pub fn nodes(&self) -> &[Node] {
    &self.nodes
  }

  /// The edges, in the order given to [`Graph::new`].
  #[must_use]
  pub fn edges(&self) -> &[Edge] {
    &self.edges
  }
}

/// How many of the nodes have the identifier.
pub(super) fn occurrences(nodes: &[Node], id: &NodeId) -> usize {
  let mut count = 0;
  for node in nodes {
    if node.id() == id {
      count += 1;
    }
  }
  count
}
