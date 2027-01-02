//! Thin I/O and TSV reader for specification sections, delegating handling and ID validation to
//! `fraktory_tool_decision::req_trace`.

mod malformed_row;
mod section_id;
mod section_list;
mod section_row;

pub use malformed_row::MalformedRow;
pub use section_id::SectionId;
pub use section_list::SectionList;
pub use section_row::SectionRow;
