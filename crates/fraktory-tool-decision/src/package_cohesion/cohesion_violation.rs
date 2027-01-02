//! A directory over the limit of the package cohesion check.

use alloc::vec::Vec;

use super::TrackedPath;

/// A directory that holds more leaves than the limit allows.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CohesionViolation {
  directory: Vec<u8>,
  members: Vec<TrackedPath>,
}

impl CohesionViolation {
  pub(super) const fn new(directory: Vec<u8>, members: Vec<TrackedPath>) -> Self {
    Self { directory, members }
  }

  /// The bytes of the directory, without a `/` at the end.
  #[must_use]
  pub fn directory(&self) -> &[u8] {
    &self.directory
  }

  /// The leaves directly in the directory, in the order of the tracked paths.
  #[must_use]
  pub fn members(&self) -> &[TrackedPath] {
    &self.members
  }

  /// The number of the members.
  #[must_use]
  pub const fn count(&self) -> usize {
    self.members.len()
  }
}
