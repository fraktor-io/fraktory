//! Helpers shared by the tests of `xtask`, including the unit tests under `src`. Depend on it only as a dev-dependency.

mod executable;
pub mod gh_stub;
mod xtask_binary;

pub use executable::write_executable;
pub use xtask_binary::{direct, script};
