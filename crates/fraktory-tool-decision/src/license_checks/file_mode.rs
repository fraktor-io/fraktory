use crate::gate::holds_at;

/// The kind of a tree entry according to its git mode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileMode {
  /// A regular file, whose content is what the checks read and what a git diff names.
  Regular,
  /// A submodule, whose files the tree does not list.
  Submodule,
  /// A symbolic link or any other mode, whose content can change without a change to its own path.
  Irregular,
}

impl FileMode {
  /// Reads the octal mode that `git ls-files --stage` prints.
  #[must_use]
  pub const fn of(mode: &[u8]) -> Self {
    if mode.len() != 6 {
      Self::Irregular
    } else if holds_at(mode, 0, b"100644") || holds_at(mode, 0, b"100755") {
      Self::Regular
    } else if holds_at(mode, 0, b"160000") {
      Self::Submodule
    } else {
      Self::Irregular
    }
  }
}
