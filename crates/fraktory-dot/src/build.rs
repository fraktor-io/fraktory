use alloc::{string::String, vec::Vec};

use fraktory_domain::attractor::{
  handler::{HandlerType, ParseHandlerTypeError},
  label::{EdgeLabel, NodeLabel, ParseEdgeLabelError, ParseNodeLabelError},
  Edge, Node, NodeId, Shape,
};

use crate::{
  attribute::Attribute, bytes::equal, statement::Statement, ParsedEdge, ParsedGraph, ParsedNode, ReadError,
  ReadErrorReason,
};

/// The attributes that a node can have.
enum NodeAttribute {
  Label,
  Shape,
  Type,
}

const fn node_attribute(name: &[u8]) -> Option<NodeAttribute> {
  if equal(name, b"label") {
    Some(NodeAttribute::Label)
  } else if equal(name, b"shape") {
    Some(NodeAttribute::Shape)
  } else if equal(name, b"type") {
    Some(NodeAttribute::Type)
  } else {
    None
  }
}

fn unsupported(written: Attribute) -> ReadError {
  ReadError::new(written.line, ReadErrorReason::UnsupportedAttribute { name: written.name })
}

fn duplicate(written: Attribute) -> ReadError {
  ReadError::new(written.line, ReadErrorReason::DuplicateAttribute { name: written.name })
}

/// Reads the value of a node's `label`. An empty value means that no label is written.
fn node_label(value: Option<String>) -> Option<NodeLabel> {
  match value {
    | None => None,
    | Some(text) => match NodeLabel::parse(text.as_str()) {
      | Ok(label) => Some(label),
      | Err(ParseNodeLabelError::Empty) => None,
    },
  }
}

/// Reads the value of `shape`. An empty value is not a shape.
fn node_shape(written: Option<Attribute>) -> Result<Option<Shape>, ReadError> {
  match written {
    | None => Ok(None),
    | Some(found) => match Shape::parse(found.value.as_str()) {
      | Ok(shape) => Ok(Some(shape)),
      | Err(error) => Err(ReadError::new(found.line, ReadErrorReason::InvalidShape(error))),
    },
  }
}

/// Reads the value of `type`. An empty value means that no type is written.
fn node_handler_type(value: Option<String>) -> Option<HandlerType> {
  match value {
    | None => None,
    | Some(text) => match HandlerType::parse(text.as_str()) {
      | Ok(handler_type) => Some(handler_type),
      | Err(ParseHandlerTypeError::Empty) => None,
    },
  }
}

/// Reads the value of an edge's `label`. An empty value means that no label is written.
fn edge_label(value: Option<String>) -> Option<EdgeLabel> {
  match value {
    | None => None,
    | Some(text) => match EdgeLabel::parse(text.as_str()) {
      | Ok(label) => Some(label),
      | Err(ParseEdgeLabelError::Empty) => None,
    },
  }
}

/// Every name is checked before the value of `shape`.
fn node(id: NodeId, attributes: Vec<Attribute>) -> Result<Node, ReadError> {
  let mut label = None;
  let mut shape = None;
  let mut handler_type = None;
  for written in attributes {
    match node_attribute(written.name.as_bytes()) {
      | Some(NodeAttribute::Label) => {
        if label.is_some() {
          return Err(duplicate(written));
        }
        label = Some(written.value);
      },
      | Some(NodeAttribute::Shape) => {
        if shape.is_some() {
          return Err(duplicate(written));
        }
        shape = Some(written);
      },
      | Some(NodeAttribute::Type) => {
        if handler_type.is_some() {
          return Err(duplicate(written));
        }
        handler_type = Some(written.value);
      },
      | None => return Err(unsupported(written)),
    }
  }
  match node_shape(shape) {
    | Ok(shape) => Ok(Node::new(id, node_label(label), shape, node_handler_type(handler_type))),
    | Err(error) => Err(error),
  }
}

fn edge(from: NodeId, to: NodeId, attributes: Vec<Attribute>) -> Result<Edge, ReadError> {
  let mut label = None;
  for written in attributes {
    if !equal(written.name.as_bytes(), b"label") {
      return Err(unsupported(written));
    }
    if label.is_some() {
      return Err(duplicate(written));
    }
    label = Some(written.value);
  }
  Ok(Edge::new(from, to, edge_label(label)))
}

/// Turns the statements into nodes and edges with the same order and lines, or returns the first problem of an
/// attribute.
pub(crate) fn build(statements: Vec<Statement>) -> Result<ParsedGraph, ReadError> {
  let mut nodes = Vec::new();
  let mut edges = Vec::new();
  for read in statements {
    match read {
      | Statement::Node { line, id, attributes } => match node(id, attributes) {
        | Ok(node) => nodes.push(ParsedNode::new(node, line)),
        | Err(error) => return Err(error),
      },
      | Statement::Edge { line, from, to, attributes } => match edge(from, to, attributes) {
        | Ok(edge) => edges.push(ParsedEdge::new(edge, line)),
        | Err(error) => return Err(error),
      },
    }
  }
  Ok(ParsedGraph::new(nodes, edges))
}
