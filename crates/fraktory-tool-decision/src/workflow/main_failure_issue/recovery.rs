//! Whether a success shows that every recorded failure is gone.

use super::FailureComparison;

/// Whether `failures` holds at least one failure and a success of the job shows that every one of them is gone.
///
/// An issue without a recorded failure does not count as recovered, because nothing shows what the success would fix.
#[must_use]
pub const fn all_failures_recovered(failures: &[FailureComparison]) -> bool {
  let mut index = 0;
  while index < failures.len() {
    if !failures[index].recovers() {
      return false;
    }
    index += 1;
  }
  !failures.is_empty()
}
