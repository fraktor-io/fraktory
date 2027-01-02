//! The roles of all tracked paths.

use alloc::vec::Vec;

use super::{InventoryGap, Role, TrackedPath};

/// Gives each of the `tracked` paths its role, in the same order.
///
/// `tracked` holds every path that git tracks under the source roots. Paths that are not Rust sources belong in it
/// too, because any file in `node/` makes `node.rs` a parent.
///
/// # Errors
///
/// Returns the first [`InventoryGap`] when a source root has no tracked path or no Rust source.
pub fn classify(tracked: &[TrackedPath]) -> Result<Vec<Role>, InventoryGap> {
  if let Some(gap) = InventoryGap::first(tracked) {
    return Err(gap);
  }
  let mut roles = Vec::new();
  let mut i = 0;
  while i < tracked.len() {
    roles.push(Role::of(&tracked[i], tracked));
    i += 1;
  }
  Ok(roles)
}
