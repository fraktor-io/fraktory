//! Why the lists of workflows are rejected.

/// The first workflow file whose listing is wrong, by its index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RegistryFault {
  /// Neither list names the file.
  Unclassified(usize),
  /// The lists name the file more than once.
  Duplicated(usize),
  /// The file is ignored without a reason.
  MissingReason(usize),
}
