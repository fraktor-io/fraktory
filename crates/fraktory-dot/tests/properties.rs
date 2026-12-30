//! Properties of `ParsedGraph::parse` over generated files.

use fraktory_dot::{ParsedGraph, ReadErrorReason};
use proptest::{
  collection::vec,
  prelude::*,
  sample::{select, Index},
};

/// One statement of a generated file: the identifier, the label, and whether a `;` follows.
type Written = (String, Option<String>, bool);

fn identifier() -> impl Strategy<Value = String> {
  "[A-Za-z_][A-Za-z0-9_]{0,6}".prop_filter("reserved", |word| {
    !["digraph", "graph", "strict", "subgraph", "node", "edge"].contains(&word.as_str())
  })
}

/// Text with many quotes, backslashes, comment marks, and line breaks.
fn label_text() -> impl Strategy<Value = String> {
  let mark = select(vec!["\"", "\\", "//", "/*", "*/", "\n", "\r\n", "\t", "\\n", "]", ",", ";", "}", " ", "承", "a"]);
  prop_oneof![any::<String>(), vec(mark, 0..12).prop_map(|marks| marks.concat())]
}

fn quoted(text: &str) -> String {
  format!("\"{}\"", text.replace('\\', "\\\\").replace('"', "\\\""))
}

fn written() -> impl Strategy<Value = Written> {
  (identifier(), proptest::option::of(label_text()), any::<bool>())
}

/// At least one blank or comment.
fn gap() -> impl Strategy<Value = String> {
  let blank = select(vec![" ", "\n", "\t", "\r\n", "/**/", "/* \" */", "/*\n*/", "/* // */", "//\n", "// /* \" }\n"]);
  vec(blank, 1..4).prop_map(|blanks| blanks.concat())
}

/// The tokens of a file that states the nodes, and whether each token is the identifier of a node.
fn tokens(statements: &[Written]) -> Vec<(String, bool)> {
  let mut tokens: Vec<(String, bool)> = ["digraph", "G", "{"].map(|token| (token.to_owned(), false)).to_vec();
  for (id, label, semicolon) in statements {
    tokens.push((id.clone(), true));
    if let Some(text) = label {
      tokens.extend(["[", "label", "=", &quoted(text), "]"].map(|token| (token.to_owned(), false)));
    }
    if *semicolon {
      tokens.push((";".to_owned(), false));
    }
  }
  tokens.push(("}".to_owned(), false));
  tokens
}

/// Pieces of DOT. Joined at random, they rarely form a valid file.
fn fragment() -> impl Strategy<Value = Vec<u8>> {
  let text = select(vec![
    "digraph",
    "graph",
    "strict",
    "subgraph",
    "node",
    "edge",
    "G",
    "a",
    "1a",
    "label",
    "shape",
    "{",
    "}",
    "[",
    "]",
    "=",
    ",",
    ";",
    ".",
    "->",
    "--",
    "-",
    ">",
    "\"",
    "\"x\"",
    "\\",
    "\\\"",
    "/",
    "//",
    "/*",
    "*/",
    "*",
    "\n",
    " ",
    "\r",
    "@",
    "digraph G {",
    "a [label=\"A\"]",
  ]);
  prop_oneof![9 => text.prop_map(|text| text.as_bytes().to_vec()), 1 => vec(any::<u8>(), 1..3)]
}

/// Reads the file, and checks that an error names a line of the file.
fn read_any(source: &[u8]) -> Result<(), TestCaseError> {
  let last_line = source.split(|byte| *byte == b'\n').count();
  if let Err(error) = ParsedGraph::parse(source) {
    prop_assert!((1..=last_line).contains(&error.line()), "{error:?}");
  }
  Ok(())
}

/// A piece of a file that is a comment or not.
#[derive(Debug, Clone)]
enum Piece {
  Text(&'static str),
  Comment(&'static str),
}

fn piece() -> impl Strategy<Value = Piece> {
  let text = select(vec![
    "a",
    "b",
    "digraph",
    "node",
    "1",
    "\"x\"",
    "\"//\"",
    "\"/*\"",
    "\"\n\"",
    "[",
    "]",
    "label",
    "=",
    ",",
    ";",
    "{",
    "}",
    "-",
    ">",
    "@",
    " ",
    "\n",
    "a [label=\"A\"]",
    "[label=\"A\"]",
  ]);
  let comment =
    select(vec!["/**/", "/* a */", "/*\n*/", "/*\n\n\"*/", "/*/*/", "/***/", "//\n", "// a\n", "// /*\n", "//\"\n"]);
  prop_oneof![2 => text.prop_map(Piece::Text), 1 => comment.prop_map(Piece::Comment)]
}

proptest! {
  /// D1 No bytes make the reader panic.
  #[test]
  fn any_bytes_are_read_without_a_panic(source in vec(any::<u8>(), 0..200)) {
    read_any(&source)?;
  }

  /// D2 No order of DOT pieces makes the reader panic.
  #[test]
  fn any_dot_pieces_are_read_without_a_panic(pieces in vec(fragment(), 0..40), complete in any::<bool>()) {
    let prefix: &[u8] = if complete { b"digraph G {" } else { b"" };
    read_any(&[prefix, pieces.concat().as_slice()].concat())?;
  }

  /// D3 A label that is written with escapes is read back unchanged.
  #[test]
  fn a_quoted_label_round_trips(text in label_text()) {
    let source = format!("digraph G {{ a [label={}] }}", quoted(&text));
    let graph = ParsedGraph::parse(source.as_bytes()).expect("the file is valid");
    prop_assert_eq!(graph.nodes().len(), 1);
    let label = graph.nodes()[0].node().label().map(ToString::to_string);
    prop_assert_eq!(label, (!text.is_empty()).then_some(text));
  }

  /// D4 The blanks, the comments, and the optional `;` change only the lines, and each line is the one of the id.
  #[test]
  fn gaps_change_only_the_lines(statements in vec(written(), 0..5), gaps in vec(gap(), 60)) {
    let mut source = String::new();
    let mut lines = Vec::new();
    for ((token, is_id), gap) in tokens(&statements).iter().zip(&gaps) {
      source.push_str(gap);
      if *is_id {
        lines.push(source.matches('\n').count() + 1);
      }
      source.push_str(token);
    }
    let graph = ParsedGraph::parse(source.as_bytes()).expect("the file is valid");
    prop_assert_eq!(graph.nodes().len(), statements.len());
    for ((node, (id, label, _)), line) in graph.nodes().iter().zip(&statements).zip(lines) {
      prop_assert_eq!(node.node().id().as_str(), id);
      let expected = label.clone().filter(|text| !text.is_empty());
      prop_assert_eq!(node.node().label().map(ToString::to_string), expected);
      prop_assert_eq!(node.line(), line);
    }
  }

  /// D5 A comment gives the same result, with the same lines, as blanks that hold as many line breaks.
  #[test]
  fn a_comment_is_the_same_as_blanks(pieces in vec(piece(), 0..30), complete in any::<bool>()) {
    let mut with_comments = String::from(if complete { "digraph G {" } else { "" });
    let mut with_blanks = with_comments.clone();
    for piece in &pieces {
      match piece {
        | Piece::Text(text) => {
          with_comments.push_str(text);
          with_blanks.push_str(text);
        },
        | Piece::Comment(comment) => {
          with_comments.push_str(comment);
          with_blanks.push(' ');
          with_blanks.push_str(&"\n".repeat(comment.matches('\n').count()));
        },
      }
    }
    prop_assert_eq!(ParsedGraph::parse(with_comments.as_bytes()), ParsedGraph::parse(with_blanks.as_bytes()));
  }

  /// D6 A block with one comma removed is rejected at the name that lost its comma.
  #[test]
  fn a_missing_comma_is_rejected(names in vec(identifier(), 2..6), removed in any::<Index>()) {
    let removed = removed.index(names.len() - 1);
    let mut source = String::from("digraph G { a [");
    for (index, name) in names.iter().enumerate() {
      source.push_str(name);
      source.push_str("=\"x\"");
      source.push_str(if index == removed || index + 1 == names.len() { "\n" } else { ",\n" });
    }
    source.push_str("] }");
    let error = ParsedGraph::parse(source.as_bytes()).expect_err("a comma is missing");
    prop_assert_eq!((error.line(), error.reason()), (removed + 2, &ReadErrorReason::MissingComma));
  }
}
