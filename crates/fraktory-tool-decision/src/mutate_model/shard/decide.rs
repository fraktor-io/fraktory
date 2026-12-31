//! Pure decision functions for dynamic `.qnt` mutation sharding and anti-skip gating.

use crate::workflow::succeeded;

/// Default number of dynamic mutation shards when `QUINT_MUTATION_SHARDS` is empty.
pub const DEFAULT_MUTATION_SHARDS: usize = 4;

/// Maximum number of dynamic mutation shards accepted by [`parse_shard_count`].
pub const MAX_MUTATION_SHARDS: usize = 16;

/// Parses a decimal unsigned integer in `raw[start..end]` with no leading zeros (except `"0"` when `allow_zero` is
/// `true`), rejecting empty slices, non-digits, and values exceeding `max_value`.
pub(super) const fn parse_bounded_decimal(
  raw: &[u8],
  start: usize,
  end: usize,
  allow_zero: bool,
  max_value: usize,
) -> Option<usize> {
  if start >= end || end > raw.len() {
    return None;
  }
  if raw[start] == b'0' {
    if allow_zero && end - start == 1 {
      return Some(0);
    }
    return None;
  }
  let mut value: usize = 0;
  let mut index = start;
  while index < end {
    let byte = raw[index];
    if byte < b'0' || byte > b'9' {
      return None;
    }
    let digit = (byte - b'0') as usize;
    if value > max_value / 10 {
      return None;
    }
    let shifted = value * 10;
    if digit > max_value - shifted {
      return None;
    }
    value = shifted + digit;
    index += 1;
  }
  Some(value)
}

/// Parses the requested shard count from `QUINT_MUTATION_SHARDS` or `--shards`.
///
/// An empty slice resolves to [`DEFAULT_MUTATION_SHARDS`]. Otherwise only canonical positive ASCII integers in
/// `1..=[MAX_MUTATION_SHARDS]` are accepted; zero, leading zeros, signs, whitespace, non-digits, and out-of-range
/// values fail closed with `None`.
#[must_use]
pub const fn parse_shard_count(raw: &[u8]) -> Option<usize> {
  if raw.is_empty() {
    return Some(DEFAULT_MUTATION_SHARDS);
  }
  parse_bounded_decimal(raw, 0, raw.len(), false, MAX_MUTATION_SHARDS)
}

/// Computes the effective number of shards for `item_count` definitions and `requested_shards`.
///
/// Returns `0` when either input is `0`; otherwise returns `min(item_count, min(requested_shards, MAX_MUTATION_SHARDS))`.
#[must_use]
pub const fn effective_shard_count(item_count: usize, requested_shards: usize) -> usize {
  if item_count == 0 || requested_shards == 0 {
    return 0;
  }
  let capped = if requested_shards > MAX_MUTATION_SHARDS { MAX_MUTATION_SHARDS } else { requested_shards };
  if item_count < capped {
    item_count
  } else {
    capped
  }
}

const fn saturating_add_u64(left: u64, right: u64) -> u64 {
  if left <= u64::MAX - right {
    left + right
  } else {
    u64::MAX
  }
}

const fn pick_lightest_shard(loads: [u64; MAX_MUTATION_SHARDS], shard_count: usize) -> usize {
  let mut best_shard: usize = 0;
  let mut best_load: u64 = loads[0];
  let mut shard: usize = 1;
  while shard < shard_count {
    let load = loads[shard];
    if load < best_load {
      best_load = load;
      best_shard = shard;
    }
    shard += 1;
  }
  best_shard
}

const fn add_shard_load(mut loads: [u64; MAX_MUTATION_SHARDS], shard: usize, delta: u64) -> [u64; MAX_MUTATION_SHARDS] {
  loads[shard] = saturating_add_u64(loads[shard], delta);
  loads
}

const fn next_lpt_item(weights: &[u64], has_prev: bool, prev_weight: u64, prev_index: usize) -> Option<usize> {
  let len = weights.len();
  let mut best_index: usize = len;
  let mut best_weight: u64 = 0;
  let mut j: usize = 0;
  while j < len {
    let w = weights[j];
    let after_prev = !has_prev || w < prev_weight || (w == prev_weight && j > prev_index);
    if after_prev && (best_index == len || w > best_weight) {
      best_index = j;
      best_weight = w;
    }
    j += 1;
  }
  if best_index < len {
    Some(best_index)
  } else {
    None
  }
}

const fn shard_for_item_loop(
  weights: &[u64],
  shard_count: usize,
  target_item: usize,
  mut loads: [u64; MAX_MUTATION_SHARDS],
) -> usize {
  let mut prev_weight: u64 = 0;
  let mut prev_index: usize = 0;
  let mut step: usize = 0;
  while step < weights.len() {
    let Some(best_index) = next_lpt_item(weights, step > 0, prev_weight, prev_index) else {
      break;
    };
    let best_shard = pick_lightest_shard(loads, shard_count);
    if best_index == target_item {
      return best_shard;
    }
    let best_weight = weights[best_index];
    loads = add_shard_load(loads, best_shard, best_weight);
    prev_weight = best_weight;
    prev_index = best_index;
    step += 1;
  }
  0
}

/// Assigns `target_item` (an index into `weights`) to a shard in `0..effective_shard_count(weights.len(), requested_shards)`
/// using deterministic weighted LPT (Largest Processing Time first).
///
/// Items are scheduled in strictly descending `(weights[i], Reverse(i))` order onto the shard with the smallest
/// accumulated weight (tie-breaking by smallest shard index). Returns `None` if `target_item >= weights.len()` or
/// `effective_shard_count(weights.len(), requested_shards) == 0`.
#[must_use]
pub const fn shard_for_item(weights: &[u64], requested_shards: usize, target_item: usize) -> Option<usize> {
  let shard_count = effective_shard_count(weights.len(), requested_shards);
  if shard_count == 0 || target_item >= weights.len() {
    return None;
  }
  Some(shard_for_item_loop(weights, shard_count, target_item, [0u64; MAX_MUTATION_SHARDS]))
}

/// Whether `item` is assigned to `shard` under [`shard_for_item`].
#[must_use]
pub const fn item_in_shard(weights: &[u64], requested_shards: usize, item: usize, shard: usize) -> bool {
  match shard_for_item(weights, requested_shards, item) {
    | Some(assigned) => assigned == shard,
    | None => false,
  }
}

/// Returns the smallest item index `>= from` assigned to `shard`, preserving the original sorted order.
#[must_use]
pub const fn next_item_in_shard(weights: &[u64], requested_shards: usize, shard: usize, from: usize) -> Option<usize> {
  let mut index = from;
  while index < weights.len() {
    if item_in_shard(weights, requested_shards, index, shard) {
      return Some(index);
    }
    index += 1;
  }
  None
}

/// Anti-skip gate for dynamic mutation sharding (`cargo xtask mutate-model-gate`).
///
/// Passes if and only if the plan job succeeded (`plan_result == "success"`), at least one shard was planned
/// (`shard_count > 0`), and the matrix job succeeded (`shards_result == "success"`). Any failure, cancellation,
/// empty matrix expansion, or skip fails closed with `false`.
#[must_use]
pub const fn mutate_model_gate_passes(plan_result: &[u8], shard_count: usize, shards_result: &[u8]) -> bool {
  succeeded(plan_result) && shard_count > 0 && succeeded(shards_result)
}
