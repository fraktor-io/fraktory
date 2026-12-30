use alloc::vec::Vec;
use core::{fmt, slice};

use super::{Edge, GraphError, NodeId};

/// Why nodes and edges do not form a [`Pipeline`](super::Pipeline). Every reason has the severity `ERROR`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PipelineError {
  /// The nodes and edges do not form a [`Graph`](super::Graph).
  Graph(GraphError),
  /// No node is a start node.
  MissingStart,
  /// Two or more nodes are start nodes. Holds the identifiers of all of them, in the given order.
  MultipleStarts(Vec<NodeId>),
  /// No node is an exit node.
  MissingExit,
  /// Two or more nodes are exit nodes. Holds the identifiers of all of them, in the given order.
  MultipleExits(Vec<NodeId>),
  /// No path leads from the start node to this node.
  UnreachableNode(NodeId),
  /// This edge enters the start node.
  StartHasIncoming(Edge),
  /// This edge leaves the exit node.
  ExitHasOutgoing(Edge),
}

impl PipelineError {
  /// The name of the broken rule.
  ///
  /// The names come from specification section 7.2, except `duplicate_node` and `edge_source_exists`, which only
  /// Fraktory has.
  #[must_use]
  pub const fn rule(&self) -> &'static str {
    match self {
      | Self::Graph(GraphError::DuplicateNode(_)) => "duplicate_node",
      | Self::Graph(GraphError::MissingSource(_)) => "edge_source_exists",
      | Self::Graph(GraphError::MissingTarget(_)) => "edge_target_exists",
      | Self::MissingStart | Self::MultipleStarts(_) => "start_node",
      | Self::MissingExit | Self::MultipleExits(_) => "terminal_node",
      | Self::UnreachableNode(_) => "reachability",
      | Self::StartHasIncoming(_) => "start_no_incoming",
      | Self::ExitHasOutgoing(_) => "exit_no_outgoing",
    }
  }

  /// The identifiers of the nodes that the reason names. Empty when the reason names no node or names an edge.
  #[must_use]
  pub fn nodes(&self) -> &[NodeId] {
    match self {
      | Self::Graph(GraphError::DuplicateNode(id)) | Self::UnreachableNode(id) => slice::from_ref(id),
      | Self::MultipleStarts(ids) | Self::MultipleExits(ids) => ids,
      | _ => &[],
    }
  }

  /// The edge that the reason names.
  #[must_use]
  pub const fn edge(&self) -> Option<&Edge> {
    match self {
      | Self::Graph(GraphError::MissingSource(edge) | GraphError::MissingTarget(edge))
      | Self::StartHasIncoming(edge)
      | Self::ExitHasOutgoing(edge) => Some(edge),
      | _ => None,
    }
  }
}

/// What is wrong and how to correct it, without the name of the rule.
impl fmt::Display for PipelineError {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      | Self::Graph(GraphError::DuplicateNode(id)) => {
        write!(f, "two or more nodes have the identifier {id}. Give each node its own identifier.")
      },
      | Self::Graph(GraphError::MissingSource(edge)) => {
        write!(f, "the edge {} -> {} leaves {0}, but no node has this identifier. ", edge.from(), edge.to())?;
        f.write_str("Add the node or correct the edge.")
      },
      | Self::Graph(GraphError::MissingTarget(edge)) => {
        write!(f, "the edge {} -> {} enters {1}, but no node has this identifier. ", edge.from(), edge.to())?;
        f.write_str("Add the node or correct the edge.")
      },
      | Self::MissingStart => {
        write!(f, "exactly one start node is required, but no node matches. {START_MATCH} Add a start node.")
      },
      | Self::MultipleStarts(ids) => {
        write_candidates(f, "start", ids)?;
        write!(f, "{START_MATCH} Rename or change the shape of the nodes that are not the start node.")
      },
      | Self::MissingExit => {
        write!(f, "exactly one exit node is required, but no node matches. {EXIT_MATCH} Add an exit node.")
      },
      | Self::MultipleExits(ids) => {
        write_candidates(f, "exit", ids)?;
        write!(f, "{EXIT_MATCH} Rename or change the shape of the nodes that are not the exit node.")
      },
      | Self::UnreachableNode(id) => {
        write!(
          f,
          "no path leads from the start node to the node {id}. Add an edge that leads to it or remove the node."
        )
      },
      | Self::StartHasIncoming(edge) => {
        write!(
          f,
          "the edge {} -> {} enters the start node. Remove the edge or change its target.",
          edge.from(),
          edge.to()
        )
      },
      | Self::ExitHasOutgoing(edge) => {
        write!(
          f,
          "the edge {} -> {} leaves the exit node. Remove the edge or change its source.",
          edge.from(),
          edge.to()
        )
      },
    }
  }
}

const START_MATCH: &str = "A node matches by shape Mdiamond or by identifier start or Start.";
const EXIT_MATCH: &str = "A node matches by shape Msquare or by identifier exit or end.";

/// Writes how many nodes match and the identifiers of all of them.
fn write_candidates(f: &mut fmt::Formatter<'_>, role: &str, ids: &[NodeId]) -> fmt::Result {
  write!(f, "exactly one {role} node is required, but {} nodes match: ", ids.len())?;
  for (index, id) in ids.iter().enumerate() {
    let separator = if index == 0 { "" } else { ", " };
    write!(f, "{separator}{id}")?;
  }
  f.write_str(". ")
}

// [impl->req~attractor-lint-rule-edge-target-exists~1]
