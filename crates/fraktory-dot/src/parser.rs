use alloc::{string::String, vec::Vec};

use fraktory_domain::attractor::NodeId;

use crate::{
  attribute::Attribute,
  lexer::next_token,
  statement::Statement,
  token::{Keyword, Position, Token, TokenKind},
  ReadError, ReadErrorReason,
};

/// The only place where bytes become a `String`.
fn string(raw: Vec<u8>, line: usize) -> Result<String, ReadError> {
  match String::from_utf8(raw) {
    | Ok(text) => Ok(text),
    | Err(_) => Err(ReadError::new(line, ReadErrorReason::InvalidUtf8)),
  }
}

/// The error for a token that the grammar does not allow at its place. At the end of the file, the line is
/// `open_line`: the line of the bracket or brace that is still open.
const fn unexpected(found: &Token, open_line: usize) -> ReadError {
  match found.kind {
    | TokenKind::End => ReadError::new(open_line, ReadErrorReason::UnexpectedEnd),
    | _ => ReadError::new(found.line, ReadErrorReason::UnexpectedToken),
  }
}

fn node_id(source: &[u8], start: usize, end: usize, line: usize) -> Result<NodeId, ReadError> {
  let spelling = string(source[start..end].to_vec(), line)?;
  match NodeId::parse(spelling.as_str()) {
    | Ok(id) => Ok(id),
    | Err(error) => Err(ReadError::new(line, ReadErrorReason::InvalidNodeId(error))),
  }
}

/// Reads the attribute whose first token is `name`.
fn attribute(source: &[u8], name: &Token, open_line: usize) -> Result<(Attribute, Position), ReadError> {
  let (start, end) = match name.kind {
    | TokenKind::Word { start, end } => (start, end),
    | TokenKind::Keyword(_) => return Err(ReadError::new(name.line, ReadErrorReason::ReservedWord)),
    | _ => return Err(unexpected(name, open_line)),
  };
  let equals = next_token(source, name.end)?;
  if !matches!(equals.kind, TokenKind::Equals) {
    return Err(unexpected(&equals, open_line));
  }
  let value = next_token(source, equals.end)?;
  match value.kind {
    | TokenKind::Text(raw) => {
      let text = string(raw, value.line)?;
      let spelling = string(source[start..end].to_vec(), name.line)?;
      Ok((Attribute { line: name.line, name: spelling, value: text }, value.end))
    },
    | _ => Err(unexpected(&value, open_line)),
  }
}

/// Reads the attributes after `open`, and returns the place after `]`.
fn attributes(source: &[u8], open: &Token) -> Result<(Vec<Attribute>, Position), ReadError> {
  let mut read = Vec::new();
  let mut name = next_token(source, open.end)?;
  loop {
    let (written, end) = attribute(source, &name, open.line)?;
    read.push(written);
    let after = next_token(source, end)?;
    match after.kind {
      | TokenKind::Comma => name = next_token(source, after.end)?,
      | TokenKind::CloseBracket => return Ok((read, after.end)),
      | TokenKind::Word { .. } | TokenKind::Keyword(_) => {
        return Err(ReadError::new(after.line, ReadErrorReason::MissingComma));
      },
      | _ => return Err(unexpected(&after, open.line)),
    }
  }
}

/// Reads the statement whose first token is `first`, and returns the place after it. An optional `;` is not read.
fn statement(source: &[u8], first: &Token, open_line: usize) -> Result<(Statement, Position), ReadError> {
  match first.kind {
    | TokenKind::Word { start, end } => {
      let id = node_id(source, start, end, first.line)?;
      let after = next_token(source, first.end)?;
      let (attributes, end) = match after.kind {
        | TokenKind::OpenBracket => attributes(source, &after)?,
        | _ => (Vec::new(), first.end),
      };
      Ok((Statement::Node { line: first.line, id, attributes }, end))
    },
    | TokenKind::Keyword(_) => Err(ReadError::new(first.line, ReadErrorReason::ReservedWord)),
    | _ => Err(unexpected(first, open_line)),
  }
}

/// Reads the token after a statement, and skips the `;` that can end the statement.
fn after_statement(source: &[u8], end: Position) -> Result<Token, ReadError> {
  let next = next_token(source, end)?;
  match next.kind {
    | TokenKind::Semicolon => next_token(source, next.end),
    | _ => Ok(next),
  }
}

/// Reads `digraph name {`, and returns the `{`.
fn header(source: &[u8]) -> Result<Token, ReadError> {
  let first = next_token(source, Position { offset: 0, line: 1 })?;
  if !matches!(first.kind, TokenKind::Keyword(Keyword::Digraph)) {
    return Err(unexpected(&first, first.line));
  }
  let name = next_token(source, first.end)?;
  match name.kind {
    | TokenKind::Word { start, .. } => {
      // A word holds only letters, digits, and `_`, and the digits are the smallest of these bytes.
      if source[start] <= b'9' {
        return Err(ReadError::new(name.line, ReadErrorReason::InvalidGraphName));
      }
    },
    | TokenKind::Keyword(_) => return Err(ReadError::new(name.line, ReadErrorReason::ReservedWord)),
    | _ => return Err(unexpected(&name, name.line)),
  }
  let open = next_token(source, name.end)?;
  match open.kind {
    | TokenKind::OpenBrace => Ok(open),
    | _ => Err(unexpected(&open, open.line)),
  }
}

/// The error of what follows the `}` that ends at `end`. Only blanks and comments can follow it.
fn trailing_error(source: &[u8], end: Position) -> Option<ReadError> {
  match next_token(source, end) {
    | Err(error) => Some(error),
    | Ok(next) => match next.kind {
      | TokenKind::End => None,
      | _ => Some(ReadError::new(next.line, ReadErrorReason::UnexpectedToken)),
    },
  }
}

/// Reads the statements of the graph up to the first syntax error, and returns that error with them.
pub(crate) fn statements(source: &[u8]) -> (Vec<Statement>, Option<ReadError>) {
  let mut read = Vec::new();
  let open = match header(source) {
    | Ok(open) => open,
    | Err(error) => return (read, Some(error)),
  };
  let mut next = next_token(source, open.end);
  loop {
    let first = match next {
      | Ok(first) => first,
      | Err(error) => return (read, Some(error)),
    };
    if matches!(first.kind, TokenKind::CloseBrace) {
      return (read, trailing_error(source, first.end));
    }
    match statement(source, &first, open.line) {
      | Ok((complete, end)) => {
        read.push(complete);
        next = after_statement(source, end);
      },
      | Err(error) => return (read, Some(error)),
    }
  }
}
