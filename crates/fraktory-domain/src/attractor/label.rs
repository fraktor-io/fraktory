//! The labels of nodes and edges, which are never empty.
//!
//! [`NodeLabel`] is the label of a node, and [`EdgeLabel`] is the label of an edge. Each has its own parse error.

mod edge_label;
mod node_label;
mod parse_edge_label_error;
mod parse_node_label_error;

pub use edge_label::EdgeLabel;
pub use node_label::NodeLabel;
pub use parse_edge_label_error::ParseEdgeLabelError;
pub use parse_node_label_error::ParseNodeLabelError;
