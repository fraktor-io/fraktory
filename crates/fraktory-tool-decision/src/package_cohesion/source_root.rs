//! The directories that hold the packages.

use crate::gate::holds_at;

/// A directory of the repository whose packages the check covers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SourceRoot {
  /// `crates/`.
  Crates,
  /// `tools/`.
  Tools,
  /// `xtask/`.
  Xtask,
}

impl SourceRoot {
  /// Whether `path`, relative to the root of the repository, lies under this directory.
  #[must_use]
  pub const fn holds(self, path: &[u8]) -> bool {
    match self {
      | Self::Crates => holds_at(path, 0, b"crates/"),
      | Self::Tools => holds_at(path, 0, b"tools/"),
      | Self::Xtask => holds_at(path, 0, b"xtask/"),
    }
  }
}
