//! Matching queue entries to the first-parent history of a merge group.

use crate::merge_pr::CommitId;

/// Synthesized boundaries of a queued PR and its original commit count.
#[derive(Debug, Clone, Copy)]
pub struct QueueEntry {
  /// Pull request number.
  pub number: u64,
  /// Commit before this entry.
  pub base: CommitId,
  /// Last synthesized commit.
  pub head: CommitId,
  /// Commits on the source PR before squashing or rebasing.
  pub commits: usize,
}

impl QueueEntry {
  const fn unique(self, entries: &[Self]) -> bool {
    let mut seen = false;
    let mut i = 0;
    while i < entries.len() {
      if entries[i].number == self.number || entries[i].head.same(self.head) {
        if seen {
          return false;
        }
        seen = true;
      }
      i += 1;
    }
    seen
  }

  /// Returns the exclusive end of this PR's span, checking each commit and its single parent.
  const fn consume(self, history: &[(CommitId, CommitId)], start: usize, base: CommitId) -> Option<usize> {
    if !self.base.same(base) {
      return None;
    }
    let mut parent = base;
    let mut i = start;
    while i < history.len() {
      let (commit, actual_parent) = history[i];
      if !actual_parent.same(parent) || i - start >= self.commits {
        return None;
      }
      i += 1;
      if commit.same(self.head) {
        return Some(i);
      }
      parent = commit;
    }
    None
  }
}

/// The half-open range of entries covering the event history in order.
/// An earlier queued PR may already be the event base or may have left the queue.
#[must_use]
pub const fn merge_group_entries(
  entries: &[QueueEntry],
  base: CommitId,
  head: CommitId,
  last: u64,
  history: &[(CommitId, CommitId)],
) -> Option<(usize, usize)> {
  let mut start = 0;
  let mut i = 0;
  while i < entries.len() {
    if entries[i].head.same(base) {
      start = i + 1;
      break;
    }
    i += 1;
  }
  let mut index = start;
  let mut cursor = 0;
  let mut parent = base;
  while index < entries.len() {
    let entry = entries[index];
    if entry.number == 0 || !entry.unique(entries) {
      return None;
    }
    let Some(end) = entry.consume(history, cursor, parent) else {
      return None;
    };
    index += 1;
    if entry.head.same(head) {
      if entry.number != last || end != history.len() {
        return None;
      }
      return Some((start, index));
    }
    cursor = end;
    parent = entry.head;
  }
  None
}
