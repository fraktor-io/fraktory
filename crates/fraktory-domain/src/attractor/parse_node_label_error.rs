/// Why `NodeLabel::parse` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseNodeLabelError {
  /// The input was empty. An unset value is `Option<NodeLabel>`; turning an empty string into `None` is the job of an
  /// outer layer.
  Empty,
}
