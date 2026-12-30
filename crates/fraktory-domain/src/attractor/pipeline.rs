use alloc::vec::Vec;

use super::{bytes, graph::occurrences, Edge, Graph, Node, NodeId, PipelineError, Shape};

/// A workflow that can start and finish: a [`Graph`] that satisfies the six structural rules of specification section 7.2.
///
/// Exactly one node is the start node and exactly one node is the exit node, every node can be reached from the start
/// node, no edge enters the start node, and no edge leaves the exit node. One node may be both.
///
/// A node is a start node when its shape is `Mdiamond` or its identifier is `start` or `Start`, and an exit node when
/// its shape is `Msquare` or its identifier is `exit` or `end`. A node that matches both by shape and by identifier
/// counts once.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Pipeline {
  graph: Graph,
  start: usize,
  exit: usize,
}

impl Pipeline {
  /// Creates a pipeline that keeps the nodes and the edges in the given order.
  ///
  /// # Errors
  ///
  /// Returns every reason why the lists do not form a pipeline. First come the reasons of [`Graph::new`], then those of
  /// the rules `start_node`, `terminal_node`, `reachability`, `start_no_incoming`, and `exit_no_outgoing`, in this
  /// order. The rules about reachability and the edges into the start node are skipped when the start node is not
  /// unique, and the rule about the edges out of the exit node is skipped when the exit node is not unique.
  pub fn new(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<Self, Vec<PipelineError>> {
    let start = find_start_node(&nodes);
    let exit = find_exit_node(&nodes);
    let mut flow = Vec::new();
    if let Ok(start) = &start {
      push_unreachable_nodes(&nodes, &edges, nodes[*start].id(), &mut flow);
      push_edges_into_start(&edges, nodes[*start].id(), &mut flow);
    }
    if let Ok(exit) = &exit {
      push_edges_out_of_exit(&edges, nodes[*exit].id(), &mut flow);
    }
    match (Graph::new(nodes, edges), start, exit) {
      | (Ok(graph), Ok(start), Ok(exit)) if flow.is_empty() => Ok(Self { graph, start, exit }),
      | (graph, start, exit) => {
        let mut errors = Vec::new();
        if let Err(reasons) = graph {
          for reason in reasons {
            errors.push(PipelineError::Graph(reason));
          }
        }
        if let Err(error) = start {
          errors.push(error);
        }
        if let Err(error) = exit {
          errors.push(error);
        }
        append(flow, &mut errors);
        Err(errors)
      },
    }
  }

  /// The graph.
  #[must_use]
  pub const fn graph(&self) -> &Graph {
    &self.graph
  }

  /// The only start node.
  #[must_use]
  pub fn start(&self) -> &Node {
    &self.graph.nodes()[self.start]
  }

  /// The only exit node.
  #[must_use]
  pub fn exit(&self) -> &Node {
    &self.graph.nodes()[self.exit]
  }
}

/// Moves the reasons to the end of the list.
fn append(reasons: Vec<PipelineError>, errors: &mut Vec<PipelineError>) {
  for reason in reasons {
    errors.push(reason);
  }
}

/// The position of the only node whose shape or identifier marks a start node.
fn find_start_node(nodes: &[Node]) -> Result<usize, PipelineError> {
  let mut position = 0;
  let mut found = Vec::new();
  for (index, node) in nodes.iter().enumerate() {
    if matches!(node.shape(), Shape::Mdiamond) || names_start_node(node.id()) {
      position = index;
      found.push(node.id().clone());
    }
  }
  match found.len() {
    | 0 => Err(PipelineError::MissingStart),
    | 1 => Ok(position),
    | _ => Err(PipelineError::MultipleStarts(found)),
  }
}

/// The position of the only node whose shape or identifier marks an exit node.
fn find_exit_node(nodes: &[Node]) -> Result<usize, PipelineError> {
  let mut position = 0;
  let mut found = Vec::new();
  for (index, node) in nodes.iter().enumerate() {
    if matches!(node.shape(), Shape::Msquare) || names_exit_node(node.id()) {
      position = index;
      found.push(node.id().clone());
    }
  }
  match found.len() {
    | 0 => Err(PipelineError::MissingExit),
    | 1 => Ok(position),
    | _ => Err(PipelineError::MultipleExits(found)),
  }
}

/// Whether the identifier marks a start node: `start` or `Start`. No other place holds these spellings.
fn names_start_node(id: &NodeId) -> bool {
  let name = id.as_str().as_bytes();
  bytes::equal(name, b"start") || bytes::equal(name, b"Start")
}

/// Whether the identifier marks an exit node: `exit` or `end`. No other place holds these spellings.
fn names_exit_node(id: &NodeId) -> bool {
  let name = id.as_str().as_bytes();
  bytes::equal(name, b"exit") || bytes::equal(name, b"end")
}

/// The identifiers of the nodes that a path from `start` leads to, in breadth-first order. An edge to an identifier
/// without a node is not followed.
fn reachable_ids(nodes: &[Node], edges: &[Edge], start: &NodeId) -> Vec<NodeId> {
  let mut reached = Vec::new();
  reached.push(start.clone());
  let mut index = 0;
  while index < reached.len() {
    for edge in edges {
      if edge.from() == &reached[index] && occurrences(nodes, edge.to()) > 0 && !contains(&reached, edge.to()) {
        reached.push(edge.to().clone());
      }
    }
    index += 1;
  }
  reached
}

/// Whether the identifier is in the list.
fn contains(ids: &[NodeId], id: &NodeId) -> bool {
  for other in ids {
    if other == id {
      return true;
    }
  }
  false
}

/// Adds one reason per node that no path from `start` leads to.
fn push_unreachable_nodes(nodes: &[Node], edges: &[Edge], start: &NodeId, errors: &mut Vec<PipelineError>) {
  let reached = reachable_ids(nodes, edges, start);
  for node in nodes {
    if !contains(&reached, node.id()) {
      errors.push(PipelineError::UnreachableNode(node.id().clone()));
    }
  }
}

/// Adds one reason per edge that enters the start node.
fn push_edges_into_start(edges: &[Edge], start: &NodeId, errors: &mut Vec<PipelineError>) {
  for edge in edges {
    if edge.to() == start {
      errors.push(PipelineError::StartHasIncoming(edge.clone()));
    }
  }
}

/// Adds one reason per edge that leaves the exit node.
fn push_edges_out_of_exit(edges: &[Edge], exit: &NodeId, errors: &mut Vec<PipelineError>) {
  for edge in edges {
    if edge.from() == exit {
      errors.push(PipelineError::ExitHasOutgoing(edge.clone()));
    }
  }
}

// [impl->req~attractor-lint-rule-start-node~1]
// [impl->req~attractor-lint-rule-terminal-node~1]
// [impl->req~attractor-lint-rule-reachability~1]
// [impl->req~attractor-lint-rule-start-no-incoming~1]
// [impl->req~attractor-lint-rule-exit-no-outgoing~1]
// [impl->req~attractor-handler-exit-node-by-id~1]
