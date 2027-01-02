//! The list of the sections of the specification, read from a TSV file.

use std::{
  collections::BTreeSet,
  path::{Path, PathBuf},
};

use fraktory_tool_decision::req_trace::{decide_section_row_reason_ok, SectionHandling as Handling};

use super::{MalformedRow, SectionId, SectionRow};
use crate::Location;

#[derive(Debug)]
pub struct SectionList {
  pub rows: Vec<SectionRow>,
}

impl SectionList {
  /// The path of the list for the requirements file `requirements`.
  pub fn path_for(requirements: &Path) -> PathBuf {
    let stem = requirements.file_stem().map(|stem| stem.to_string_lossy().into_owned()).unwrap_or_default();
    requirements.with_file_name(format!("{stem}.sections.tsv"))
  }

  pub fn read(path: &Path, text: &str, malformed: &mut Vec<MalformedRow>) -> Self {
    let mut rows: Vec<SectionRow> = Vec::new();
    let mut seen = BTreeSet::new();
    for (index, line) in text.lines().enumerate() {
      if line.is_empty() || line.starts_with('#') {
        continue;
      }
      let location = Location { path: path.to_owned(), line: index + 1 };
      let malformed_row =
        |detail: Option<String>| MalformedRow { location: location.clone(), line: line.to_owned(), detail };
      let columns: Vec<&str> = line.split('\t').collect();
      let (id, title, handling, reason) = match columns.as_slice() {
        | [id, title, handling] => (*id, *title, *handling, ""),
        | [id, title, handling, reason] => (*id, *title, *handling, *reason),
        | _ => {
          malformed.push(malformed_row(None));
          continue;
        },
      };
      let Some(handling) = Handling::parse_bytes(handling.as_bytes()) else {
        malformed.push(malformed_row(None));
        continue;
      };
      let Some(id) = SectionId::parse(id).filter(|_| !title.is_empty()) else {
        malformed.push(malformed_row(None));
        continue;
      };
      if !decide_section_row_reason_ok(handling, reason.trim().is_empty()) {
        malformed.push(malformed_row(Some(String::from("対象外と未着手には理由が要る"))));
        continue;
      }
      if !seen.insert(id.clone()) {
        malformed.push(malformed_row(Some(format!("{id} が2回ある"))));
        continue;
      }
      rows.push(SectionRow { id, handling, location });
    }
    Self { rows }
  }

  pub fn contains(&self, id: &SectionId) -> bool {
    self.rows.iter().any(|row| &row.id == id)
  }

  pub fn count(&self, handling: Handling) -> usize {
    self.rows.iter().filter(|row| row.handling == handling).count()
  }
}
