//! A row of the section list.

use fraktory_tool_decision::req_trace::SectionHandling as Handling;

use super::SectionId;
use crate::Location;

#[derive(Debug)]
pub struct SectionRow {
  pub id: SectionId,
  pub handling: Handling,
  pub location: Location,
}
