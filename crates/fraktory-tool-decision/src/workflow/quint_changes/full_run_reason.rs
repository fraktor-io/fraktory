//! Why every check runs.

/// Why [`super::decide`] asks for every check.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FullRunReason {
  /// The event compares with no base.
  EventAlwaysRuns,
  /// The base is empty, all zeros, or not a commit.
  NoBase,
  /// The changed paths could not be listed.
  ChangesUnknown,
  /// A path that the checks themselves depend on changed.
  InfrastructureChanged,
  /// A `.qnt` file that no check reaches changed.
  UnknownModelChanged,
  /// The imports could not be read, name a missing model, or form a cycle.
  ImportsUnknown,
}
