//! One import between two models.

/// `importer` imports `imported`. Both are indexes in the list of models.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ModelImport {
  /// The model whose file holds the `import`.
  pub importer: usize,
  /// The model that the `import` names.
  pub imported: usize,
}

impl ModelImport {
  /// Whether both models exist and the imported one comes first. When this holds for every import, no model imports
  /// itself through others.
  #[must_use]
  pub(crate) const fn is_ordered(self, model_count: usize) -> bool {
    self.imported < self.importer && self.importer < model_count
  }
}
