//! Byte comparisons for Aeneas-verified parsers.

/// Whether `left` and `right` hold the same bytes.
///
/// Reads by index in a `while` loop, because the standard equality of slices becomes a bodiless declaration (axiom)
/// in Aeneas. Constants are read by callers without a loop, because Aeneas cannot join loop states that borrow a global.
#[must_use]
pub(crate) const fn equal(left: &[u8], right: &[u8]) -> bool {
  if left.len() != right.len() {
    return false;
  }
  let mut index = 0;
  while index < left.len() {
    if left[index] != right[index] {
      return false;
    }
    index += 1;
  }
  true
}
