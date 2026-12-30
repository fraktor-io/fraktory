//! Dependency checks for a pull request or merge group.

use crate::{gate::holds_at, mutate_model::changes::path_end};

/// A dependency ecosystem with its own manifest and license policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LicenseCheck {
  /// Cargo workspace.
  Rust,
  /// npm dependency tree.
  Npm,
}

impl LicenseCheck {
  /// Whether the NUL-separated git diff includes a relevant path.
  #[must_use]
  pub const fn required(self, paths: &[u8]) -> bool {
    let mut start = 0;
    while start < paths.len() {
      let end = path_end(paths, start);
      if self.relevant(paths, start, end) {
        return true;
      }
      if end >= paths.len() {
        return false;
      }
      start = end + 1;
    }
    false
  }

  const fn relevant(self, paths: &[u8], start: usize, end: usize) -> bool {
    if named(paths, start, end, b"deny.toml", true) || named(paths, start, end, b".gitmodules", true) {
      return true;
    }
    match self {
      | Self::Rust => named(paths, start, end, b"Cargo.toml", false) || named(paths, start, end, b"Cargo.lock", false),
      | Self::Npm => {
        named(paths, start, end, b"package.json", false)
          || named(paths, start, end, b"package-lock.json", false)
          || named(paths, start, end, b"npm-shrinkwrap.json", false)
          || named(paths, start, end, b"yarn.lock", false)
          || named(paths, start, end, b"pnpm-lock.yaml", false)
          || named(paths, start, end, b"bun.lock", false)
          || named(paths, start, end, b"deno.lock", false)
          || named(paths, start, end, b"npm-licenses.toml", true)
      },
    }
  }
}

const fn named(paths: &[u8], start: usize, end: usize, name: &[u8], root_only: bool) -> bool {
  if start > end || end > paths.len() || end - start < name.len() {
    return false;
  }
  let at = end - name.len();
  (at == start || (!root_only && paths[at - 1] == b'/')) && holds_at(paths, at, name)
}

/// Whether the complete SPDX requirement, including any exception, belongs to an allowlist applicable to this dependency.
#[must_use]
pub const fn permits(common: bool, development_only: bool, development: bool) -> bool {
  common || (development && development_only)
}
