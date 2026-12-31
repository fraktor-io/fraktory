//! Dynamic sharding decisions for `.qnt` model mutation testing (`cargo xtask mutate-model-plan`,
//! `cargo xtask mutate-model --shard <index>/<total>`, and `cargo xtask mutate-model-gate`).
//!
//! - [`parse_shard_count`]: validates `QUINT_MUTATION_SHARDS` / `--shards` (empty uses [`DEFAULT_MUTATION_SHARDS`],
//!   only canonical positive integers in `1..=[MAX_MUTATION_SHARDS]` are accepted).
//! - [`effective_shard_count`]: clamps the shard count to the number of definitions and [`MAX_MUTATION_SHARDS`].
//! - [`shard_for_item`], [`item_in_shard`], and [`next_item_in_shard`]: deterministic weighted LPT assignment that
//!   covers every definition exactly once while preserving the original sorted order within each shard.
//! - [`ShardSpec`]: parses `<index>/<total>` shard selectors with fail-closed validation.
//! - [`mutate_model_gate_passes`]: anti-skip gate requiring `plan_result == "success"`, `shard_count > 0`, and
//!   `shards_result == "success"`.

mod decide;
mod shard_spec;

pub use decide::effective_shard_count;
pub use decide::item_in_shard;
pub use decide::mutate_model_gate_passes;
pub use decide::next_item_in_shard;
pub use decide::parse_shard_count;
pub use decide::shard_for_item;
pub use decide::DEFAULT_MUTATION_SHARDS;
pub use decide::MAX_MUTATION_SHARDS;
pub use shard_spec::ShardSpec;
