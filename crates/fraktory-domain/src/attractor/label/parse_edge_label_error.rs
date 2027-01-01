/// Why `EdgeLabel::parse` failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParseEdgeLabelError {
  /// The input was empty. An unset value is `Option<EdgeLabel>`; turning an empty string into `None` is the job of an
  /// outer layer.
  Empty,
}
