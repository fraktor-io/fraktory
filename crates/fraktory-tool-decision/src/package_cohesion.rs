//! The decisions behind the package cohesion check: what each tracked path is to the package that holds it, which
//! directories hold too many of them, and which prefixes too many of them share.
//!
//! [`classify`] gives every tracked path exactly one [`Role`]. It asks for a `src` segment and not for a fixed number
//! of directories above it, so `crates/<package>/src` and `crates/<group>/<role>/src` follow the same rule. A
//! [`SourceRoot`] without tracked paths or without Rust sources is an [`InventoryGap`], because an empty inventory
//! would pass every limit. [`find_violations`] counts the leaves directly in each directory, the ones of its
//! subdirectories left out, and the files of each directory that share a prefix. It returns a [`CohesionViolation`]
//! for each directory and each prefix over its limit.
//!
//! The reference models are `models/tooling/package_cohesion.qnt` for the roles and
//! `models/tooling/package_cohesion_limits.qnt` for the limits.

mod classify;
mod cohesion_violation;
mod find_violations;
mod inventory_gap;
mod prefix;
mod role;
mod source_root;
mod tracked_path;

pub use classify::classify;
pub use cohesion_violation::CohesionViolation;
pub use find_violations::find_violations;
pub use inventory_gap::InventoryGap;
pub use role::Role;
pub use source_root::SourceRoot;
pub use tracked_path::TrackedPath;
