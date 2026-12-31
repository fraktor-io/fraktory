//! What one changed path means for the models.

/// One changed path after its model has been looked up.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChangedPath {
  /// The checks themselves depend on the path.
  Infrastructure,
  /// The path is the model with this index.
  Model(usize),
  /// The path is a `.qnt` file that no check reaches: deleted, renamed, outside `models/`, or not registered.
  UnknownModel,
  /// The path cannot change the result of a check.
  Unrelated,
}
