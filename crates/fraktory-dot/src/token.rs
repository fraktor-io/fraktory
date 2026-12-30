use alloc::vec::Vec;

/// A place in the source.
#[derive(Clone, Copy)]
pub(crate) struct Position {
  /// The number of bytes before the place.
  pub(crate) offset: usize,
  /// The line of the place, counted from 1.
  pub(crate) line: usize,
}

/// A lowercase word that the grammar reserves.
pub(crate) enum Keyword {
  Digraph,
  Graph,
  Strict,
  Subgraph,
  Node,
  Edge,
}

pub(crate) enum TokenKind {
  Keyword(Keyword),
  /// The longest run of `[A-Za-z0-9_]`, from `start` up to but not including `end`. It can start with a digit.
  Word {
    start: usize,
    end: usize,
  },
  /// The bytes of a quoted string, with escapes resolved. They can be invalid UTF-8.
  Text(Vec<u8>),
  OpenBrace,
  CloseBrace,
  OpenBracket,
  CloseBracket,
  Equals,
  Comma,
  Semicolon,
  Dot,
  /// `->`.
  Arrow,
  /// `--`.
  UndirectedLine,
  /// The end of the source.
  End,
}

pub(crate) struct Token {
  pub(crate) kind: TokenKind,
  /// The line where the token starts.
  pub(crate) line: usize,
  /// The place after the token.
  pub(crate) end: Position,
}
