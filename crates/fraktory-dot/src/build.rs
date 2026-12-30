use alloc::{string::String, vec::Vec};

use fraktory_domain::attractor::{Node, NodeId, NodeLabel, ParseNodeLabelError};

use crate::{attribute::Attribute, bytes::equal, statement::Statement, ParsedNode, ReadError, ReadErrorReason};

/// The attributes that a node can have.
enum NodeAttribute {
  Label,
}

const fn node_attribute(name: &[u8]) -> Option<NodeAttribute> {
  if equal(name, b"label") {
    Some(NodeAttribute::Label)
  } else {
    None
  }
}

/// Reads the value of `label`. An empty value means that no label is written.
fn node_label(value: Option<String>) -> Option<NodeLabel> {
  match value {
    | None => None,
    | Some(text) => match NodeLabel::parse(text.as_str()) {
      | Ok(label) => Some(label),
      | Err(ParseNodeLabelError::Empty) => None,
    },
  }
}

fn node(id: NodeId, attributes: Vec<Attribute>) -> Result<Node, ReadError> {
  let mut label = None;
  for written in attributes {
    match node_attribute(written.name.as_bytes()) {
      | Some(NodeAttribute::Label) => {
        if label.is_some() {
          return Err(ReadError::new(written.line, ReadErrorReason::DuplicateAttribute { name: written.name }));
        }
        label = Some(written.value);
      },
      | None => {
        return Err(ReadError::new(written.line, ReadErrorReason::UnsupportedAttribute { name: written.name }));
      },
    }
  }
  Ok(Node::new(id, node_label(label), None, None))
}

/// Turns the statements into nodes with the same order and lines, or returns the first problem of an attribute.
pub(crate) fn build(statements: Vec<Statement>) -> Result<Vec<ParsedNode>, ReadError> {
  let mut nodes = Vec::new();
  for read in statements {
    match read {
      | Statement::Node { line, id, attributes } => match node(id, attributes) {
        | Ok(node) => nodes.push(ParsedNode::new(node, line)),
        | Err(error) => return Err(error),
      },
    }
  }
  Ok(nodes)
}
