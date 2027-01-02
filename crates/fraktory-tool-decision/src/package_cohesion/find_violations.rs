//! The directories with too many leaves.

use alloc::vec::Vec;

use super::{classify::classify, CohesionViolation, InventoryGap, Role, TrackedPath};

/// How many leaves a directory may hold directly.
const LEAF_LIMIT: usize = 20;

/// Finds every directory that holds more than 20 leaves directly, once each and in the order of its first leaf.
///
/// An empty list means that the tracked paths pass.
///
/// The caller passes each path once, as `git ls-tree -rz --name-only` prints it. A repeated path counts again, so it
/// can report a directory too many but never hides one.
///
/// # Errors
///
/// Returns the [`InventoryGap`] that [`classify`] finds.
pub fn find_violations(tracked: &[TrackedPath]) -> Result<Vec<CohesionViolation>, InventoryGap> {
  let roles = match classify(tracked) {
    | Ok(roles) => roles,
    | Err(gap) => return Err(gap),
  };
  let mut violations = Vec::new();
  let mut i = 0;
  while i < tracked.len() {
    if opens_directory(tracked, &roles, i) {
      let members = leaves_beside(&tracked[i], tracked, &roles);
      if members.len() > LEAF_LIMIT {
        violations.push(CohesionViolation::new(tracked[i].directory(), members));
      }
    }
    i += 1;
  }
  Ok(violations)
}

/// Whether the path at `at` is the first leaf of its directory.
fn opens_directory(tracked: &[TrackedPath], roles: &[Role], at: usize) -> bool {
  if !is_leaf(roles[at]) {
    return false;
  }
  let mut i = 0;
  while i < at {
    if is_leaf(roles[i]) && tracked[i].is_beside(&tracked[at]) {
      return false;
    }
    i += 1;
  }
  true
}

/// The leaves in the directory of `path`, in the order of `tracked`.
fn leaves_beside(path: &TrackedPath, tracked: &[TrackedPath], roles: &[Role]) -> Vec<TrackedPath> {
  let mut leaves = Vec::new();
  let mut i = 0;
  while i < tracked.len() {
    if is_leaf(roles[i]) && tracked[i].is_beside(path) {
      leaves.push(tracked[i].clone());
    }
    i += 1;
  }
  leaves
}

const fn is_leaf(role: Role) -> bool {
  matches!(role, Role::Leaf)
}
