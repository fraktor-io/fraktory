use super::{label::EdgeLabel, NodeId};

/// A directed line from one node to another (specification section 2.7).
///
/// An edge alone does not know whether its ends exist; [`Graph`](super::Graph) checks that.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
  from: NodeId,
  to: NodeId,
  label: Option<EdgeLabel>,
}

impl Edge {
  /// Creates an edge, where a `label` of `None` means that the label is not written.
  #[must_use]
  pub const fn new(from: NodeId, to: NodeId, label: Option<EdgeLabel>) -> Self {
    Self { from, to, label }
  }

  /// The identifier of the node that the edge leaves.
  #[must_use]
  pub const fn from(&self) -> &NodeId {
    &self.from
  }

  /// The identifier of the node that the edge enters.
  #[must_use]
  pub const fn to(&self) -> &NodeId {
    &self.to
  }

  /// The written label.
  #[must_use]
  pub const fn label(&self) -> Option<&EdgeLabel> {
    self.label.as_ref()
  }
}
