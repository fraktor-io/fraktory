use super::{handler::HandlerType, label::NodeLabel, NodeId, Shape};

/// One unit of work in a workflow graph (specification section 2.6).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Node {
  id: NodeId,
  label: Option<NodeLabel>,
  shape: Shape,
  handler: HandlerType,
}

impl Node {
  /// Creates a node from its written attributes, where `None` means that the attribute is not written.
  ///
  /// The shape defaults to [`Shape::Box`]. The handler is `handler_type` when it is written, and otherwise the built-in
  /// handler of the shape.
  #[must_use]
  pub fn new(id: NodeId, label: Option<NodeLabel>, shape: Option<Shape>, handler_type: Option<HandlerType>) -> Self {
    let shape = shape.unwrap_or(Shape::Box);
    Self { id, label, shape, handler: HandlerType::resolve(handler_type, shape) }
  }

  /// The identifier, unique within a [`Graph`](super::Graph).
  #[must_use]
  pub const fn id(&self) -> &NodeId {
    &self.id
  }

  /// The written label.
  #[must_use]
  pub const fn label(&self) -> Option<&NodeLabel> {
    self.label.as_ref()
  }

  /// The name to show: the label, or the identifier when there is no label.
  #[must_use]
  pub fn display_name(&self) -> &str {
    match &self.label {
      | Some(label) => label.as_str(),
      | None => self.id.as_str(),
    }
  }

  /// The shape.
  #[must_use]
  pub const fn shape(&self) -> Shape {
    self.shape
  }

  /// The handler type that the attributes name. Whether a handler is registered under it is not checked here.
  #[must_use]
  pub const fn handler(&self) -> &HandlerType {
    &self.handler
  }
}
