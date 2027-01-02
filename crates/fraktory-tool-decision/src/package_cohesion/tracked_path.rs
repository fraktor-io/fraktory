//! A path that git tracks.

use alloc::vec::Vec;

use super::SourceRoot;
use crate::gate::{holds_at, holds_range_at};

/// A path that git tracks, relative to the root of the repository.
///
/// Git separates segments with `/` and never prints an empty one, so the rules match a segment together with the `/`
/// on both sides.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TrackedPath {
  bytes: Vec<u8>,
}

impl TrackedPath {
  /// Wraps the bytes of a path as `git ls-tree -z --name-only` prints it.
  #[must_use]
  pub const fn new(bytes: Vec<u8>) -> Self {
    Self { bytes }
  }

  /// The bytes of the path.
  #[must_use]
  pub fn as_bytes(&self) -> &[u8] {
    &self.bytes
  }

  /// Whether the path is a `.rs` file below a `src` segment of a source root.
  pub(super) fn is_rust_source(&self) -> bool {
    let path = self.as_bytes();
    in_source_root(path) && ends_with(path, b".rs") && has_src_segment(path)
  }

  /// Whether the path is the `lib.rs` or the `main.rs` of a `src` directory.
  pub(super) fn is_entry(&self) -> bool {
    let path = self.as_bytes();
    ends_with(path, b"/src/lib.rs") || ends_with(path, b"/src/main.rs")
  }

  /// Whether the name of the file ends with `_test.rs`.
  pub(super) fn is_unit_test(&self) -> bool {
    ends_with(self.as_bytes(), b"_test.rs")
  }

  /// Whether the path lies in the directory that the `.rs` file at `source` names without its extension.
  pub(super) fn is_in_directory_named_like(&self, source: &Self) -> bool {
    let (path, source) = (self.as_bytes(), source.as_bytes());
    if source.len() < 3 {
      return false;
    }
    let stem_end = source.len() - 3;
    path.len() > stem_end && path[stem_end] == b'/' && holds_range_at(path, 0, source, 0, stem_end)
  }

  /// The bytes of the directory that holds the path, without the `/` after it.
  pub(super) fn directory(&self) -> Vec<u8> {
    let path = self.as_bytes();
    path[..directory_len(path)].to_vec()
  }

  /// Whether the path lies directly in the directory that holds `other`.
  pub(super) fn is_beside(&self, other: &Self) -> bool {
    let (path, other) = (self.as_bytes(), other.as_bytes());
    let len = directory_len(other);
    directory_len(path) == len && holds_range_at(path, 0, other, 0, len)
  }

  /// Whether the byte at `end` is a `_` in the name of the file, with something on both sides before the `.rs`.
  pub(super) fn splits_at(&self, end: usize) -> bool {
    let path = self.as_bytes();
    end < path.len() && path[end] == b'_' && directory_len(path) + 1 < end && path.len() - end > 4
  }

  /// The bytes of the name of the file before `end`.
  pub(super) fn prefix(&self, end: usize) -> Vec<u8> {
    let path = self.as_bytes();
    path[directory_len(path) + 1..end].to_vec()
  }

  /// Whether the path lies beside `other`, starts like it up to the `_` at `end`, and goes on before the `.rs`.
  pub(super) fn continues(&self, other: &Self, end: usize) -> bool {
    let (path, other) = (self.as_bytes(), other.as_bytes());
    end < path.len()
      && path.len() - end > 4
      && directory_len(path) == directory_len(other)
      && holds_range_at(path, 0, other, 0, end + 1)
  }

  /// Whether the path is the `.rs` file beside `other` whose name is the one of `other` before `end`.
  pub(super) fn is_head_of(&self, other: &Self, end: usize) -> bool {
    let (path, other) = (self.as_bytes(), other.as_bytes());
    end < path.len() && path.len() - end == 3 && holds_range_at(path, 0, other, 0, end)
  }
}

/// The index of the last `/`, or 0 when there is none.
const fn directory_len(path: &[u8]) -> usize {
  let mut end = path.len();
  while end > 0 {
    end -= 1;
    if path[end] == b'/' {
      return end;
    }
  }
  0
}

const fn in_source_root(path: &[u8]) -> bool {
  SourceRoot::Crates.holds(path) || SourceRoot::Tools.holds(path) || SourceRoot::Xtask.holds(path)
}

const fn ends_with(path: &[u8], suffix: &[u8]) -> bool {
  path.len() >= suffix.len() && holds_at(path, path.len() - suffix.len(), suffix)
}

// スライスの定数をループの中で読むと Aeneas が止まるので、分ける（docs/lean-verification.md の「適用範囲の制約」）。
const fn src_segment_at(path: &[u8], at: usize) -> bool {
  holds_at(path, at, b"/src/")
}

const fn has_src_segment(path: &[u8]) -> bool {
  let mut at = 0;
  while at < path.len() {
    if src_segment_at(path, at) {
      return true;
    }
    at += 1;
  }
  false
}
