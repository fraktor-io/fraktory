use super::{Definition, FileMode};

/// An entry of the repository tree as the license checks see it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TreeEntry {
  mode: FileMode,
  definition: Option<Definition>,
}

impl TreeEntry {
  /// Combines the mode of an entry with the definition its path names, if any.
  #[must_use]
  pub const fn new(mode: FileMode, definition: Option<Definition>) -> Self {
    Self { mode, definition }
  }

  /// The kind of the entry according to its git mode.
  #[must_use]
  pub const fn mode(self) -> FileMode {
    self.mode
  }

  const fn supported(self) -> bool {
    match (self.mode, self.definition) {
      | (FileMode::Submodule, _) | (FileMode::Irregular, Some(_)) => false,
      | (FileMode::Regular | FileMode::Irregular, None) => true,
      | (FileMode::Regular, Some(definition)) => definition.covered(),
    }
  }

  /// Returns the index of the first entry that the root checks cannot inspect.
  #[must_use]
  pub const fn first_unsupported(tree: &[Self]) -> Option<usize> {
    let mut i = 0;
    while i < tree.len() {
      if !tree[i].supported() {
        return Some(i);
      }
      i += 1;
    }
    None
  }
}
