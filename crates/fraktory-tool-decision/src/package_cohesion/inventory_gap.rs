//! Why the tracked paths cannot be classified.

use super::{SourceRoot, TrackedPath};

/// What the tracked paths lack.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InventoryGap {
  /// No tracked path lies under the directory.
  MissingRoot(SourceRoot),
  /// Paths lie under the directory, but none is a `.rs` file below a `src` directory.
  NoRustSource(SourceRoot),
}

impl InventoryGap {
  /// The first gap in the order of [`SourceRoot`].
  pub(super) fn first(tracked: &[TrackedPath]) -> Option<Self> {
    if let Some(gap) = Self::under(SourceRoot::Crates, tracked) {
      return Some(gap);
    }
    if let Some(gap) = Self::under(SourceRoot::Tools, tracked) {
      return Some(gap);
    }
    Self::under(SourceRoot::Xtask, tracked)
  }

  fn under(root: SourceRoot, tracked: &[TrackedPath]) -> Option<Self> {
    if !any_path(root, tracked) {
      Some(Self::MissingRoot(root))
    } else if !any_source(root, tracked) {
      Some(Self::NoRustSource(root))
    } else {
      None
    }
  }
}

fn any_path(root: SourceRoot, tracked: &[TrackedPath]) -> bool {
  let mut i = 0;
  while i < tracked.len() {
    if root.holds(tracked[i].as_bytes()) {
      return true;
    }
    i += 1;
  }
  false
}

fn any_source(root: SourceRoot, tracked: &[TrackedPath]) -> bool {
  let mut i = 0;
  while i < tracked.len() {
    let path = &tracked[i];
    if root.holds(path.as_bytes()) && path.is_rust_source() {
      return true;
    }
    i += 1;
  }
  false
}
