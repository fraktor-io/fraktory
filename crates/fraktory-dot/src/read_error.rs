use super::ReadErrorReason;

/// Why a DOT file was rejected, and where.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadError {
  line: usize,
  reason: ReadErrorReason,
}

impl ReadError {
  pub(crate) const fn new(line: usize, reason: ReadErrorReason) -> Self {
    Self { line, reason }
  }

  /// The line, counted from 1. Only `\n` starts a new line.
  #[must_use]
  pub const fn line(&self) -> usize {
    self.line
  }

  /// The reason.
  #[must_use]
  pub const fn reason(&self) -> &ReadErrorReason {
    &self.reason
  }
}
