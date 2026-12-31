//! Exclusive mutation testing job groups (`attractor` and `tooling`).

use crate::{gate::holds_range_at, workflow::equal};

const ATTRACTOR_PREFIX: &[u8] = b"models/attractor/";
const TOOLING_PREFIX: &[u8] = b"models/tooling/";
const MUTANTS_SUFFIX: &[u8] = b".mutants.json";

/// Exclusive mutation testing group for `models/**/*.mutants.json`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutationGroup {
  /// Attractor model mutation definitions (`models/attractor/*.mutants.json`).
  Attractor,
  /// Tooling model mutation definitions (`models/tooling/*.mutants.json`).
  Tooling,
}

impl MutationGroup {
  /// Parses a CLI group name (`attractor` or `tooling`). Unknown values fail closed with `None`.
  #[must_use]
  pub const fn parse(raw: &[u8]) -> Option<Self> {
    if equal(raw, b"attractor") {
      Some(Self::Attractor)
    } else if equal(raw, b"tooling") {
      Some(Self::Tooling)
    } else {
      None
    }
  }

  /// Classifies a repository-relative `*.mutants.json` path into an exclusive group.
  ///
  /// Only `models/attractor/<name>.mutants.json` and `models/tooling/<name>.mutants.json` with a non-empty,
  /// single-segment `<name>` are accepted. Any other path (unknown directory, nested subdirectory, or malformed
  /// filename) fails closed with `None`.
  #[must_use]
  pub const fn classify_definition_path(path: &[u8]) -> Option<Self> {
    if matches_group_path(path, ATTRACTOR_PREFIX) {
      Some(Self::Attractor)
    } else if matches_group_path(path, TOOLING_PREFIX) {
      Some(Self::Tooling)
    } else {
      None
    }
  }
}

const fn matches_group_path(path: &[u8], prefix: &[u8]) -> bool {
  let min_len = prefix.len() + 1 + MUTANTS_SUFFIX.len();
  if path.len() < min_len {
    return false;
  }
  if !holds_range_at(path, 0, prefix, 0, prefix.len()) {
    return false;
  }
  let suffix_start = path.len() - MUTANTS_SUFFIX.len();
  if !holds_range_at(path, suffix_start, MUTANTS_SUFFIX, 0, MUTANTS_SUFFIX.len()) {
    return false;
  }
  !has_slash(path, prefix.len(), suffix_start)
}

const fn has_slash(path: &[u8], mut index: usize, end: usize) -> bool {
  while index < end {
    if path[index] == b'/' {
      return true;
    }
    index += 1;
  }
  false
}
