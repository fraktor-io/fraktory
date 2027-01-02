//! The directories with too many leaves, and the prefixes that too many of their files share.

use alloc::vec::Vec;

use super::{classify::classify, prefix::add_prefix_violations, CohesionViolation, InventoryGap, Role, TrackedPath};

/// How many leaves a directory may hold directly.
const LEAF_LIMIT: usize = 20;

/// Finds every directory that holds more than 20 leaves directly, and every prefix that more than 5 files of one
/// directory share, once each.
///
/// Directories come first, in the order of their first leaf. Prefixes follow, in the order of the first leaf that goes
/// on after the prefix and a `_` (not `foo.rs` for `foo`), shorter ones first in one leaf. An empty list means a pass.
///
/// A leaf has one prefix for every `_` of its name with something on both sides, so `foo_bar_baz.rs` counts for `foo`
/// and for `foo_bar`. The leaf or the parent `foo.rs` counts for `foo` as well, but needs such a leaf beside it.
///
/// The caller passes each path once, as `git ls-tree -rz --name-only` prints it. A repeated path counts again, so it
/// can report a violation too many but never hides one.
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
        violations.push(CohesionViolation::new(tracked[i].directory(), None, members));
      }
    }
    i += 1;
  }
  Ok(add_prefix_violations(violations, tracked, &roles))
}

/// Whether the path at `at` is the first leaf of its directory.
fn opens_directory(tracked: &[TrackedPath], roles: &[Role], at: usize) -> bool {
  if !roles[at].is_leaf() {
    return false;
  }
  let mut i = 0;
  while i < at {
    if roles[i].is_leaf() && tracked[i].is_beside(&tracked[at]) {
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
    if roles[i].is_leaf() && tracked[i].is_beside(path) {
      leaves.push(tracked[i].clone());
    }
    i += 1;
  }
  leaves
}
