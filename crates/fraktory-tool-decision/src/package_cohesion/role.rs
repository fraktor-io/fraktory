//! What a tracked path is to its package.

use super::TrackedPath;

/// What a tracked path is to its package. Every path has exactly one role.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Role {
  /// `lib.rs` or `main.rs` directly in a `src` directory.
  Entry,
  /// A source whose name ends with `_test.rs`.
  UnitTest,
  /// Another source with a directory of the same name beside it, such as `node.rs` beside `node/`.
  Parent,
  /// Any other source. `mod.rs`, `tests.rs`, and names that end with `_tests.rs` get no exception.
  Leaf,
  /// A path that is not a `.rs` file below a `src` directory of a source root.
  Outside,
}

impl Role {
  /// The role of `path` among all `tracked` paths, the ones outside the sources included.
  pub(super) fn of(path: &TrackedPath, tracked: &[TrackedPath]) -> Self {
    if !path.is_rust_source() {
      Self::Outside
    } else if path.is_entry() {
      Self::Entry
    } else if path.is_unit_test() {
      Self::UnitTest
    } else if has_same_named_directory(path, tracked) {
      Self::Parent
    } else {
      Self::Leaf
    }
  }

  pub(super) const fn is_leaf(self) -> bool {
    matches!(self, Self::Leaf)
  }
}

fn has_same_named_directory(source: &TrackedPath, tracked: &[TrackedPath]) -> bool {
  let mut i = 0;
  while i < tracked.len() {
    if tracked[i].is_in_directory_named_like(source) {
      return true;
    }
    i += 1;
  }
  false
}
