//! Parsed `<index>/<total>` shard selector for `cargo xtask mutate-model --shard`.

use super::decide::{parse_bounded_decimal, MAX_MUTATION_SHARDS};

/// Validated `<index>/<total>` shard selector (`0 <= index < total <= MAX_MUTATION_SHARDS`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ShardSpec {
  index: usize,
  total: usize,
}

impl ShardSpec {
  /// Returns the zero-based shard index (`0 <= index < total`).
  #[must_use]
  pub const fn index(self) -> usize {
    self.index
  }

  /// Returns the total number of shards (`1 <= total <= MAX_MUTATION_SHARDS`).
  #[must_use]
  pub const fn total(self) -> usize {
    self.total
  }

  /// Parses `<index>/<total>` from ASCII bytes, failing closed on malformed or out-of-range inputs.
  #[must_use]
  pub const fn parse(raw: &[u8]) -> Option<Self> {
    let mut slash = 0;
    while slash < raw.len() && raw[slash] != b'/' {
      slash += 1;
    }
    if slash == 0 || slash + 1 >= raw.len() {
      return None;
    }
    let Some(index) = parse_bounded_decimal(raw, 0, slash, true, MAX_MUTATION_SHARDS) else {
      return None;
    };
    let Some(total) = parse_bounded_decimal(raw, slash + 1, raw.len(), false, MAX_MUTATION_SHARDS) else {
      return None;
    };
    if index >= total {
      return None;
    }
    Some(Self { index, total })
  }
}
