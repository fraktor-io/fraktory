//! The EARS template names and the check of a statement against the form.

use fraktory_tool_decision::req_trace::{check_ears_statement, EarsType};

use super::FormProblem;

/// Parses a Japanese EARS template name by delegating to `fraktory_tool_decision`.
pub fn parse_ears_type(name: &str) -> Option<EarsType> {
  EarsType::parse_bytes(name.as_bytes())
}

/// Japanese display label for `EarsType`.
pub const fn ears_type_label(ears: EarsType) -> &'static str {
  match ears {
    | EarsType::Ubiquitous => "常時",
    | EarsType::EventDriven => "事象",
    | EarsType::StateDriven => "状態",
    | EarsType::Optional => "任意の機能",
    | EarsType::Unwanted => "望まない振る舞い",
  }
}

/// Checks the statement against the form by delegating to `fraktory_tool_decision::req_trace::check_ears_statement`.
pub fn check(statement: &str, ears: Option<EarsType>) -> Vec<FormProblem> {
  let report = check_ears_statement(statement.as_bytes(), ears);
  let mut problems = Vec::new();
  if report.not_one_sentence {
    problems.push(FormProblem::NotOneSentence { full_stops: report.full_stops });
  }
  if report.not_shall {
    problems.push(FormProblem::NotShall);
  }
  if report.parenthetical {
    problems.push(FormProblem::Parenthetical);
  }
  if report.opening_mismatch {
    if let Some(ears) = ears {
      problems.push(FormProblem::Opening(ears));
    }
  }
  problems
}
