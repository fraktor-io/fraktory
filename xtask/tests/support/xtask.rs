//! Cargo can replace target/debug/xtask even on a fresh build. Keep the lock through
//! process exit so a wrapper cannot replace the executable while another test uses it.

use std::{
  path::Path,
  process::Command,
  sync::{PoisonError, RwLock, TryLockError},
};

static BINARY: RwLock<()> = RwLock::new(());

pub fn direct<T>(run: impl FnOnce(&mut Command) -> T) -> T {
  let _guard = BINARY.read().unwrap_or_else(PoisonError::into_inner);
  run(&mut Command::new(env!("CARGO_BIN_EXE_xtask")))
}

pub fn script<T>(path: &Path, run: impl FnOnce(&mut Command) -> T) -> T {
  let _guard = BINARY.write().unwrap_or_else(PoisonError::into_inner);
  run(Command::new("bash").arg(path))
}

#[test]
fn rebuild_and_direct_execution_exclude_each_other() {
  direct(|_| assert!(matches!(BINARY.try_write(), Err(TryLockError::WouldBlock))));
  script(Path::new("unused"), |_| assert!(matches!(BINARY.try_read(), Err(TryLockError::WouldBlock))));
}
