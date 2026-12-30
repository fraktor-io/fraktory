use alloc::{string::String, vec::Vec};

use fraktory_domain::attractor::NodeId;

use crate::{
  attribute::Attribute,
  lexer::{advance, next_token, skip_blank, Blank},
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

/// Adds the part of a name that `part` holds to `spelling`, and returns the place after it.
fn append_name_part(
  source: &[u8],
  part: &Token,
  open_line: usize,
  spelling: &mut Vec<u8>,
) -> Result<Position, ReadError> {
  match part.kind {
    | TokenKind::Word { start, end } => {
      spelling.extend_from_slice(&source[start..end]);
      Ok(part.end)
    },
    | TokenKind::Keyword(_) => Err(ReadError::new(part.line, ReadErrorReason::ReservedWord)),
    | _ => Err(unexpected(part, open_line)),
  }
}

/// Reads the name whose first token is `first`, and returns the token after it. `.` joins the parts of a name.
fn attribute_name(source: &[u8], first: &Token, open_line: usize) -> Result<(String, Token), ReadError> {
  let mut spelling = Vec::new();
  let mut end = append_name_part(source, first, open_line, &mut spelling)?;
  loop {
    let after = next_token(source, end)?;
    if !matches!(after.kind, TokenKind::Dot) {
      return Ok((string(spelling, first.line)?, after));
    }
    spelling.push(b'.');
    let part = next_token(source, after.end)?;
    end = append_name_part(source, &part, open_line, &mut spelling)?;
  }
}

/// Reads the value after `equals`.
fn attribute_value(source: &[u8], equals: &Token, open_line: usize) -> Result<(String, Position), ReadError> {
  if let Blank::End { end } = skip_blank(source, equals.end.offset) {
    if end < source.len() {
      let line = advance(source, equals.end, end).line;
      match source[end] {
        | b'"' | b']' | b',' | b';' | b'}' => {},
        | b'<' => return Err(ReadError::new(line, ReadErrorReason::HtmlLabel)),
        | _ => return Err(ReadError::new(line, ReadErrorReason::UnquotedValue)),
      }
    }
  }
  let value = next_token(source, equals.end)?;
  match value.kind {
    | TokenKind::Text(raw) => Ok((string(raw, value.line)?, value.end)),
    | _ => Err(unexpected(&value, open_line)),
  }
}

/// Reads the attribute whose first token is `first`.
fn attribute(source: &[u8], first: &Token, open_line: usize) -> Result<(Attribute, Position), ReadError> {
  let (name, equals) = attribute_name(source, first, open_line)?;
  if !matches!(equals.kind, TokenKind::Equals) {
    return Err(unexpected(&equals, open_line));
  }
  let (value, end) = attribute_value(source, &equals, open_line)?;
  Ok((Attribute { line: first.line, name, value }, end))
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

/// Reads the attributes that can start at `next`, and returns the place after them. `end` is the place before `next`.
fn optional_attributes(source: &[u8], end: Position, next: &Token) -> Result<(Vec<Attribute>, Position), ReadError> {
  match next.kind {
    | TokenKind::OpenBracket => attributes(source, next),
    | _ => Ok((Vec::new(), end)),
  }
}

/// Reads the rest of the edge that leaves `from`, after its `->`.
fn edge(source: &[u8], line: usize, from: NodeId, arrow: &Token) -> Result<(Statement, Position), ReadError> {
  let target = next_token(source, arrow.end)?;
  let to = match target.kind {
    | TokenKind::Word { start, end } => node_id(source, start, end, target.line)?,
    | TokenKind::Keyword(Keyword::Subgraph) | TokenKind::OpenBrace => {
      return Err(ReadError::new(target.line, ReadErrorReason::Subgraph));
    },
    | TokenKind::Keyword(_) => return Err(ReadError::new(target.line, ReadErrorReason::ReservedWord)),
    | _ => return Err(unexpected(&target, target.line)),
  };
  let after = next_token(source, target.end)?;
  match after.kind {
    | TokenKind::Arrow => Err(ReadError::new(after.line, ReadErrorReason::ChainedEdge)),
    | TokenKind::UndirectedLine => Err(ReadError::new(after.line, ReadErrorReason::UndirectedEdge)),
    | _ => {
      let (attributes, end) = optional_attributes(source, target.end, &after)?;
      Ok((Statement::Edge { line, from, to, attributes }, end))
    },
  }
}

/// The error for the reserved word `word` where a statement starts.
fn reserved_statement(source: &[u8], first: &Token, word: &Keyword) -> ReadError {
  let opens_block = matches!(next_token(source, first.end), Ok(Token { kind: TokenKind::OpenBracket, .. }));
  let reason = match word {
    | Keyword::Subgraph => ReadErrorReason::Subgraph,
    | Keyword::Node | Keyword::Edge if opens_block => ReadErrorReason::DefaultBlock,
    | Keyword::Graph if opens_block => ReadErrorReason::GraphAttribute,
    | _ => ReadErrorReason::ReservedWord,
  };
  ReadError::new(first.line, reason)
}

/// Reads the statement whose first token is `first`, and returns the place after it. An optional `;` is not read.
fn statement(source: &[u8], first: &Token, open_line: usize) -> Result<(Statement, Position), ReadError> {
  match &first.kind {
    | TokenKind::Word { start, end } => {
      let id = node_id(source, *start, *end, first.line)?;
      let after = next_token(source, first.end)?;
      match after.kind {
        | TokenKind::Arrow => edge(source, first.line, id, &after),
        | TokenKind::UndirectedLine => Err(ReadError::new(after.line, ReadErrorReason::UndirectedEdge)),
        | TokenKind::Equals => Err(ReadError::new(first.line, ReadErrorReason::GraphAttribute)),
        | _ => {
          let (attributes, end) = optional_attributes(source, first.end, &after)?;
          Ok((Statement::Node { line: first.line, id, attributes }, end))
        },
      }
    },
    | TokenKind::Keyword(word) => Err(reserved_statement(source, first, word)),
    | TokenKind::OpenBrace => Err(ReadError::new(first.line, ReadErrorReason::Subgraph)),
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
  match first.kind {
    | TokenKind::Keyword(Keyword::Digraph) => {},
    | TokenKind::Keyword(Keyword::Graph) => {
      return Err(ReadError::new(first.line, ReadErrorReason::UndirectedGraph));
    },
    | TokenKind::Keyword(Keyword::Strict) => return Err(ReadError::new(first.line, ReadErrorReason::StrictGraph)),
    | _ => return Err(unexpected(&first, first.line)),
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
      | TokenKind::Keyword(Keyword::Digraph | Keyword::Graph | Keyword::Strict) => {
        Some(ReadError::new(next.line, ReadErrorReason::MultipleGraphs))
      },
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

// [impl->req~attractor-dot-single-digraph~1]
// [impl->req~attractor-dot-directed-edges-only~1]
// [impl->req~attractor-dot-attribute-commas~1]
// [impl->req~attractor-dot-optional-semicolons~1]
