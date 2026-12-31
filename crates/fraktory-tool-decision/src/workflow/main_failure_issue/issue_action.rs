//! What to do with the issues of a finished job.

/// The only change to GitHub issues that one finished job asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IssueAction {
  /// Leave every issue as it is.
  NoOp,
  /// Open a new automated issue for the job.
  CreateIssue,
  /// Comment on the open automated issue with this number.
  CommentExisting(u64),
  /// Close the open automated issue with this number.
  CloseIssue(u64),
}
