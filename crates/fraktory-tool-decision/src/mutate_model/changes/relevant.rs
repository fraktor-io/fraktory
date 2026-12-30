//! Which changed paths the mutation testing depends on.

use crate::gate::holds_range_at;

/// With NUL-separated target paths, a changed path matches a definition's model, MBT or code, or an input shared by all definitions.
#[must_use]
pub const fn relevant(path: &[u8], start: usize, end: usize, targets: &[u8]) -> bool {
  if start > end || end > path.len() {
    return false;
  }
  if common(path, start, end) {
    return true;
  }
  let mut index = 0;
  while index < targets.len() {
    let stop = path_end(targets, index);
    if under_range(path, start, end, targets, index, stop) {
      return true;
    }
    if stop >= targets.len() {
      return false;
    }
    index = stop + 1;
  }
  false
}

const fn common(path: &[u8], start: usize, end: usize) -> bool {
  under(path, start, end, b"scripts/mutate-model-changes.sh")
    || under(path, start, end, b"xtask/src/mutate_model.rs")
    || under(path, start, end, b"xtask/src/mutate_model")
    || under(path, start, end, b"xtask/src/quint_lean.rs")
    || under(path, start, end, b"xtask/src/main.rs")
    || under(path, start, end, b"crates/quint-lean/src")
    || under(path, start, end, b".github/workflows/ci.yml")
    || under(path, start, end, b".github/actions/quint-evaluator")
    || under(path, start, end, b"Cargo.lock")
    || under(path, start, end, b"rust-toolchain.toml")
    || under(path, start, end, b"Cargo.toml")
    || under(path, start, end, b".cargo/config.toml")
    || under(path, start, end, b"xtask/Cargo.toml")
    || under(path, start, end, b"xtask/src/quint_verify.rs")
    || under(path, start, end, b"xtask/src/ci.rs")
    || under(path, start, end, b"crates/quint-lean/Cargo.toml")
    || under(path, start, end, b"crates/fraktory-domain/Cargo.toml")
    || under(path, start, end, b"crates/fraktory-domain/src/lib.rs")
    || under(path, start, end, b"crates/fraktory-tool-decision/Cargo.toml")
    || under(path, start, end, b"crates/fraktory-tool-decision/src/lib.rs")
    || under(path, start, end, b"mise.toml")
}

/// Whether any path of `changed` is relevant. `changed` holds the paths that `git diff --name-only -z` prints, each
/// ended by a NUL byte.
#[must_use]
pub const fn any_relevant(changed: &[u8], targets: &[u8]) -> bool {
  let mut start = 0;
  while start < changed.len() {
    let end = path_end(changed, start);
    if relevant(changed, start, end, targets) {
      return true;
    }
    if end >= changed.len() {
      return false;
    }
    start = end + 1;
  }
  false
}

/// The end of the path that starts at `start`: the index of the next NUL byte, or the length of `changed`.
pub(crate) const fn path_end(changed: &[u8], start: usize) -> usize {
  let mut index = start;
  while index < changed.len() {
    if changed[index] == 0 {
      return index;
    }
    index += 1;
  }
  changed.len()
}

/// Whether `path[start..end]` is `prefix` or lies under it.
pub(crate) const fn under(path: &[u8], start: usize, end: usize, prefix: &[u8]) -> bool {
  under_range(path, start, end, prefix, 0, prefix.len())
}

const fn under_range(path: &[u8], start: usize, end: usize, prefixes: &[u8], first: usize, limit: usize) -> bool {
  if start > end
    || first >= limit
    || end - start < limit - first
    || !holds_range_at(path, start, prefixes, first, limit)
  {
    return false;
  }
  let len = limit - first;
  end - start == len || (start + len < path.len() && path[start + len] == b'/')
}
