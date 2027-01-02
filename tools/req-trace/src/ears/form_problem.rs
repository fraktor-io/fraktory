//! A way a requirement statement breaks the form.

use std::fmt;

use fraktory_tool_decision::req_trace::EarsType;

use super::parse::ears_type_label;

/// A way a statement breaks the form.
#[derive(Debug)]
pub enum FormProblem {
  NotOneSentence { full_stops: usize },
  NotShall,
  Parenthetical,
  Opening(EarsType),
}

impl fmt::Display for FormProblem {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    match self {
      | Self::NotOneSentence { full_stops } => write!(f, "の文が1文でない（「。」が {full_stops} 個ある）"),
      | Self::NotShall => write!(f, "の文が「なければならない。」で終わらない"),
      | Self::Parenthetical => write!(f, "の文に括弧の補足がある"),
      | Self::Opening(ears) => write!(f, "の文の書き出しが EARS の型（{}）と合わない", ears_type_label(*ears)),
    }
  }
}
