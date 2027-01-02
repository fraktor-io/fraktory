//! Cargo can replace target/debug/xtask even on a fresh build. Keep the lock through
//! process exit so a wrapper cannot replace the executable while another test uses it.

use std::{
  path::Path,
  process::Command,
  sync::{PoisonError, RwLock},
};

#[cfg(test)]
#[path = "xtask_binary_test.rs"]
mod tests;

static BINARY: RwLock<()> = RwLock::new(());

/// Lets `run` start the `xtask` executable at `xtask_bin`, which no [`script`] replaces until `run` returns.
///
/// The caller passes the path, because Cargo gives it only to the integration tests of `xtask`.
///
/// Calling [`direct`] or [`script`] from inside `run` can deadlock.
pub fn direct<T>(xtask_bin: &Path, run: impl FnOnce(&mut Command) -> T) -> T {
  let _guard = BINARY.read().unwrap_or_else(PoisonError::into_inner);
  run(&mut Command::new(xtask_bin))
}

/// Lets `run` start the script at `path`, which may rebuild `xtask`, while no other [`direct`] or [`script`] runs.
///
/// Calling [`direct`] or [`script`] from inside `run` can deadlock.
pub fn script<T>(path: &Path, run: impl FnOnce(&mut Command) -> T) -> T {
  let _guard = BINARY.write().unwrap_or_else(PoisonError::into_inner);
  run(Command::new("bash").arg(path))
}
