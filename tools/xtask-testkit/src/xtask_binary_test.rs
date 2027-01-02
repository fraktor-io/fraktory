use std::{path::Path, sync::TryLockError};

use super::{direct, script, BINARY};

#[test]
fn rebuild_and_direct_execution_exclude_each_other() {
  direct(Path::new("unused"), |_| assert!(matches!(BINARY.try_write(), Err(TryLockError::WouldBlock))));
  script(Path::new("unused"), |_| assert!(matches!(BINARY.try_read(), Err(TryLockError::WouldBlock))));
}
