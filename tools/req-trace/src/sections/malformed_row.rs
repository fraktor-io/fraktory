//! A row of the section list that cannot be read.

use crate::Location;

/// A row of the list that cannot be read, with what is wrong when it is more than the shape of the row.
#[derive(Debug)]
pub struct MalformedRow {
  pub location: Location,
  pub line: String,
  pub detail: Option<String>,
}
