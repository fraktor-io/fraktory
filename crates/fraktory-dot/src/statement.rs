use alloc::vec::Vec;

use fraktory_domain::attractor::NodeId;

use crate::attribute::Attribute;

/// One statement of the grammar (specification section 2.2).
pub(crate) enum Statement {
  /// `id [name = "value", …]`.
  Node {
    /// The line of the identifier.
    line: usize,
    id: NodeId,
    attributes: Vec<Attribute>,
  },
}
