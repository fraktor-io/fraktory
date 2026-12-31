//! How the lists of workflows name one workflow file.

/// How often each list names one workflow file of the repository.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WorkflowListing {
  /// How often the list of monitored workflows names the file.
  pub monitored: usize,
  /// How often the list of ignored workflows names the file.
  pub ignored: usize,
  /// Whether an ignored entry of the file gives a reason that is not blank.
  pub has_reason: bool,
}
