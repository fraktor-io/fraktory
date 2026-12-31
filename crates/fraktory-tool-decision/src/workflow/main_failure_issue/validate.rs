//! Whether every workflow file is classified.

use super::{RegistryFault, WorkflowListing};

/// Accepts the lists only when every workflow file is either monitored once, or ignored once with a reason.
///
/// # Errors
///
/// Returns the first file, in the order of `listings`, that is unclassified, duplicated, or ignored without a reason.
pub const fn validate_workflow_registry(listings: &[WorkflowListing]) -> Result<(), RegistryFault> {
  let mut index = 0;
  while index < listings.len() {
    let listing = listings[index];
    match (listing.monitored, listing.ignored) {
      | (0, 0) => return Err(RegistryFault::Unclassified(index)),
      | (1, 0) => {},
      | (0, 1) => {
        if !listing.has_reason {
          return Err(RegistryFault::MissingReason(index));
        }
      },
      | _ => return Err(RegistryFault::Duplicated(index)),
    }
    index += 1;
  }
  Ok(())
}
