use crate::{
  bytes::equal,
  string_literal::{self, StringLiteral},
  token::{Keyword, Position, Token, TokenKind},
  ReadError, ReadErrorReason,
};

/// What starts at a `/`.
enum Comment {
  Absent,
  Closed { end: usize },
  Unterminated,
}

/// Where the blanks and comments end.
pub(crate) enum Blank {
  End { end: usize },
  UnterminatedComment { start: usize },
}

const fn is_space(byte: u8) -> bool {
  matches!(byte, b' ' | b'\t' | b'\r' | b'\n')
}

const fn is_word(byte: u8) -> bool {
  matches!(byte, b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'_')
}

/// The offset of the first line break at or after `start`, or the length of the source.
const fn line_comment_end(source: &[u8], start: usize) -> usize {
  let mut index = start;
  while index < source.len() {
    if source[index] == b'\n' {
      return index;
    }
    index += 1;
  }
  index
}

/// The offset after the first `*/` at or after `start`.
const fn block_comment_end(source: &[u8], start: usize) -> Option<usize> {
  let mut index = start;
  while index < source.len() {
    if source[index] == b'*' && index + 1 < source.len() && source[index + 1] == b'/' {
      return Some(index + 2);
    }
    index += 1;
  }
  None
}

/// Reads the comment whose `/` is at `start`.
const fn comment(source: &[u8], start: usize) -> Comment {
  if start + 1 >= source.len() {
    return Comment::Absent;
  }
  match source[start + 1] {
    | b'/' => Comment::Closed { end: line_comment_end(source, start + 2) },
    | b'*' => match block_comment_end(source, start + 2) {
      | Some(end) => Comment::Closed { end },
      | None => Comment::Unterminated,
    },
    | _ => Comment::Absent,
  }
}

/// Skips the blanks and comments from `start`.
pub(crate) const fn skip_blank(source: &[u8], start: usize) -> Blank {
  let mut index = start;
  while index < source.len() {
    let byte = source[index];
    if is_space(byte) {
      index += 1;
    } else if byte == b'/' {
      match comment(source, index) {
        | Comment::Closed { end } => index = end,
        | Comment::Unterminated => return Blank::UnterminatedComment { start: index },
        | Comment::Absent => return Blank::End { end: index },
      }
    } else {
      return Blank::End { end: index };
    }
  }
  Blank::End { end: index }
}

/// The offset after the longest run of word bytes from `start`.
const fn word_end(source: &[u8], start: usize) -> usize {
  let mut index = start;
  while index < source.len() {
    if !is_word(source[index]) {
      return index;
    }
    index += 1;
  }
  index
}

/// The number of line breaks from `start` up to but not including `end`.
const fn line_breaks(source: &[u8], start: usize, end: usize) -> usize {
  let mut count: usize = 0;
  let mut index = start;
  while index < end && index < source.len() {
    if source[index] == b'\n' {
      count = count.saturating_add(1);
    }
    index += 1;
  }
  count
}

/// Moves `from` forward to `offset`.
pub(crate) const fn advance(source: &[u8], from: Position, offset: usize) -> Position {
  Position { offset, line: from.line.saturating_add(line_breaks(source, from.offset, offset)) }
}

const fn keyword(word: &[u8]) -> Option<Keyword> {
  if equal(word, b"digraph") {
    Some(Keyword::Digraph)
  } else if equal(word, b"graph") {
    Some(Keyword::Graph)
  } else if equal(word, b"strict") {
    Some(Keyword::Strict)
  } else if equal(word, b"subgraph") {
    Some(Keyword::Subgraph)
  } else if equal(word, b"node") {
    Some(Keyword::Node)
  } else if equal(word, b"edge") {
    Some(Keyword::Edge)
  } else {
    None
  }
}

const fn punctuation(byte: u8) -> Option<TokenKind> {
  match byte {
    | b'{' => Some(TokenKind::OpenBrace),
    | b'}' => Some(TokenKind::CloseBrace),
    | b'[' => Some(TokenKind::OpenBracket),
    | b']' => Some(TokenKind::CloseBracket),
    | b'=' => Some(TokenKind::Equals),
    | b',' => Some(TokenKind::Comma),
    | b';' => Some(TokenKind::Semicolon),
    | b'.' => Some(TokenKind::Dot),
    | _ => None,
  }
}

/// A token that holds no line break, from `start` up to but not including `end`.
const fn on_one_line(kind: TokenKind, start: Position, end: usize) -> Token {
  Token { kind, line: start.line, end: Position { offset: end, line: start.line } }
}

fn word(source: &[u8], start: Position) -> Token {
  let end = word_end(source, start.offset);
  let kind = match keyword(&source[start.offset..end]) {
    | Some(reserved) => TokenKind::Keyword(reserved),
    | None => TokenKind::Word { start: start.offset, end },
  };
  on_one_line(kind, start, end)
}

/// Reads the string whose opening quote is at `start`.
fn text(source: &[u8], start: Position) -> Result<Token, ReadError> {
  match string_literal::read(source, start.offset + 1) {
    | StringLiteral::Closed { value, end } => {
      Ok(Token { kind: TokenKind::Text(value), line: start.line, end: advance(source, start, end) })
    },
    | StringLiteral::Unterminated => Err(ReadError::new(start.line, ReadErrorReason::UnterminatedString)),
    | StringLiteral::InvalidEscape { at } => {
      Err(ReadError::new(advance(source, start, at).line, ReadErrorReason::InvalidEscape))
    },
  }
}

/// Reads the `->` or the `--` whose first `-` is at `start`.
const fn line_operator(source: &[u8], start: Position) -> Result<Token, ReadError> {
  if start.offset + 1 < source.len() {
    match source[start.offset + 1] {
      | b'>' => return Ok(on_one_line(TokenKind::Arrow, start, start.offset + 2)),
      | b'-' => return Ok(on_one_line(TokenKind::UndirectedLine, start, start.offset + 2)),
      | _ => {},
    }
  }
  Err(ReadError::new(start.line, ReadErrorReason::UnexpectedCharacter))
}

/// Skips the blanks and comments from `from`, and reads one token.
///
/// This is the only place where a quote starts a string.
pub(crate) fn next_token(source: &[u8], from: Position) -> Result<Token, ReadError> {
  match skip_blank(source, from.offset) {
    | Blank::UnterminatedComment { start } => {
      Err(ReadError::new(advance(source, from, start).line, ReadErrorReason::UnterminatedComment))
    },
    | Blank::End { end } => {
      let start = advance(source, from, end);
      if start.offset >= source.len() {
        return Ok(on_one_line(TokenKind::End, start, start.offset));
      }
      let byte = source[start.offset];
      if byte == b'"' {
        text(source, start)
      } else if byte == b'-' {
        line_operator(source, start)
      } else if is_word(byte) {
        Ok(word(source, start))
      } else {
        match punctuation(byte) {
          | Some(kind) => Ok(on_one_line(kind, start, start.offset + 1)),
          | None => Err(ReadError::new(start.line, ReadErrorReason::UnexpectedCharacter)),
        }
      }
    },
  }
}

// [impl->req~attractor-dot-multiline-attribute-block~1]
// [impl->req~attractor-dot-comments~1]
