//! The id of a section of the specification.

use std::fmt;

use fraktory_tool_decision::req_trace::is_valid_section_id;

/// A section of the specification as a source line names it: `§2.6` or `付録 C`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct SectionId(String);

impl SectionId {
  /// Every section named in `text`, in order.
  pub fn find_all(text: &str) -> Vec<Self> {
    let mut sections = Vec::new();
    for (start, marker) in text.match_indices(['§', '付']) {
      let rest = &text[start + marker.len()..];
      if marker == "§" {
        let number: String = rest.chars().take_while(|c| c.is_ascii_digit() || *c == '.').collect();
        let number = number.trim_end_matches('.');
        let candidate = format!("§{number}");
        if is_valid_section_id(candidate.as_bytes()) {
          sections.push(Self(candidate));
        }
      } else if let Some(letter) = rest.strip_prefix('録').map(|after| after.trim_start_matches(' ')) {
        if let Some(letter) = letter.chars().next() {
          let candidate = format!("付録 {letter}");
          if is_valid_section_id(candidate.as_bytes()) {
            sections.push(Self(candidate));
          }
        }
      }
    }
    sections
  }

  /// The section when `text` is exactly one valid section id.
  pub(super) fn parse(text: &str) -> Option<Self> {
    is_valid_section_id(text.as_bytes()).then(|| Self(text.to_owned()))
  }
}

impl fmt::Display for SectionId {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    f.write_str(&self.0)
  }
}
