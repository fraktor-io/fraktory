//! A directory or a file name prefix over the limits of the package cohesion check.

use alloc::vec::Vec;

use super::TrackedPath;

/// A directory that holds more leaves than the limit allows, or more files that share the prefix of their name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CohesionViolation {
  directory: Vec<u8>,
  name_prefix: Option<Vec<u8>>,
  members: Vec<TrackedPath>,
}

impl CohesionViolation {
  pub(super) const fn new(directory: Vec<u8>, name_prefix: Option<Vec<u8>>, members: Vec<TrackedPath>) -> Self {
    Self { directory, name_prefix, members }
  }

  /// The bytes of the directory, without a `/` at the end.
  #[must_use]
  pub fn directory(&self) -> &[u8] {
    &self.directory
  }

  /// The prefix that the members share, without the `_` after it, or `None` when the directory itself holds too many
  /// leaves.
  #[must_use]
  pub fn prefix(&self) -> Option<&[u8]> {
    match &self.name_prefix {
      | Some(bytes) => Some(bytes),
      | None => None,
    }
  }

  /// The files that count towards the limit, in the order of the tracked paths: the leaves directly in the directory,
  /// or the files that share the prefix.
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
