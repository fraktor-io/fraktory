//! The prefixes that too many files of a directory share.
//!
//! The leaf at `at` and the index `end` of a `_` in it stand for its directory and the prefix of its name before the
//! `_`.

use alloc::vec::Vec;

use super::{CohesionViolation, Role, TrackedPath};

/// How many files of a directory may share a prefix.
const PREFIX_LIMIT: usize = 5;

/// Adds a violation to `violations` for every prefix that more than 5 files of a directory share, once each.
pub(super) fn add_prefix_violations(
  mut violations: Vec<CohesionViolation>,
  tracked: &[TrackedPath],
  roles: &[Role],
) -> Vec<CohesionViolation> {
  let mut i = 0;
  while i < tracked.len() {
    if roles[i].is_leaf() {
      violations = add_violations_of(violations, tracked, roles, i);
    }
    i += 1;
  }
  violations
}

/// Adds the violations for the prefixes that the leaf at `at` is the first one to have.
fn add_violations_of(
  mut violations: Vec<CohesionViolation>,
  tracked: &[TrackedPath],
  roles: &[Role],
  at: usize,
) -> Vec<CohesionViolation> {
  let leaf = &tracked[at];
  let mut end = 0;
  while end < leaf.as_bytes().len() {
    if leaf.splits_at(end) && opens_prefix(tracked, roles, at, end) {
      let members = sharing_prefix(leaf, end, tracked, roles);
      if members.len() > PREFIX_LIMIT {
        violations.push(CohesionViolation::new(leaf.directory(), Some(leaf.prefix(end)), members));
      }
    }
    end += 1;
  }
  violations
}

/// Whether no leaf before the one at `at` has its prefix before `end`.
fn opens_prefix(tracked: &[TrackedPath], roles: &[Role], at: usize, end: usize) -> bool {
  let mut i = 0;
  while i < at {
    if roles[i].is_leaf() && tracked[i].continues(&tracked[at], end) {
      return false;
    }
    i += 1;
  }
  true
}

/// The files that share the prefix of `leaf` before `end`, in the order of `tracked`.
fn sharing_prefix(leaf: &TrackedPath, end: usize, tracked: &[TrackedPath], roles: &[Role]) -> Vec<TrackedPath> {
  let mut members = Vec::new();
  let mut i = 0;
  while i < tracked.len() {
    if shares_prefix(&tracked[i], roles[i], leaf, end) {
      members.push(tracked[i].clone());
    }
    i += 1;
  }
  members
}

/// Whether the name of `path` goes on after the prefix of `leaf` before `end`, or is that prefix.
fn shares_prefix(path: &TrackedPath, role: Role, leaf: &TrackedPath, end: usize) -> bool {
  match role {
    | Role::Leaf => path.continues(leaf, end) || path.is_head_of(leaf, end),
    | Role::Parent => path.is_head_of(leaf, end),
    | Role::Entry | Role::UnitTest | Role::Outside => false,
  }
}
