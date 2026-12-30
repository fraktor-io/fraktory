//! License policy and coverage of dependency definitions.

mod definition;
mod file_mode;
mod license_check;
mod tree_entry;

pub use definition::Definition;
pub use file_mode::FileMode;
pub use license_check::permits;
pub use license_check::LicenseCheck;
pub use tree_entry::TreeEntry;
