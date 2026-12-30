//! License policy and coverage of dependency definitions.

mod definition;
mod license_check;

pub use definition::Definition;
pub use license_check::permits;
pub use license_check::LicenseCheck;
