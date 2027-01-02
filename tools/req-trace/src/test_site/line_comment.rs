//! Whether a line of a source file is a line comment of its own.

use std::str::FromStr;

use proc_macro2::{TokenStream, TokenTree};

/// An identifier that stands in for a line, to find out whether the line is code or inside a literal or a comment.
const PROBE: &str = "__req_trace_probe__";

/// Whether the line `line` (from 1) of `text` is a line comment of its own: it starts with `//` and is not a doc
/// comment (`///` but not `////`, or `//!`), and it is not inside a literal or a block comment. The lexer decides the
/// last part: with the line replaced by an identifier, the identifier is a token only when the line was code level.
pub fn is_line_comment(text: &str, line: usize) -> bool {
  let Some(line_text) = text.lines().nth(line - 1).map(str::trim_start) else {
    return false;
  };
  let doc = (line_text.starts_with("///") && !line_text.starts_with("////")) || line_text.starts_with("//!");
  if !line_text.starts_with("//") || doc {
    return false;
  }
  let probed: String = text
    .lines()
    .enumerate()
    .map(|(index, original)| if index + 1 == line { PROBE } else { original })
    .collect::<Vec<_>>()
    .join("\n");
  TokenStream::from_str(&probed).is_ok_and(|stream| has_probe(stream, line))
}

fn has_probe(stream: TokenStream, line: usize) -> bool {
  stream.into_iter().any(|tree| match tree {
    | TokenTree::Ident(ident) => ident == PROBE && ident.span().start().line == line,
    | TokenTree::Group(group) => has_probe(group.stream(), line),
    | TokenTree::Punct(_) | TokenTree::Literal(_) => false,
  })
}
