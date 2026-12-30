//! The decision of `cargo xtask check-local-paths`: whether a line of a tracked file holds the home directory of a real
//! user on macOS, Linux, or Windows.
//!
//! Names that nobody has to hide (placeholders and the fixed users of CI runners) are exceptions by name, never by file.

mod decide;

pub use decide::exposes_home;
pub use decide::is_allowed_name;
