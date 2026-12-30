//! Files that `ParsedGraph::parse` reads, and what it reads from them.

use fraktory_dot::{ParsedGraph, ParsedNode};

/// The line, the identifier, and the name to show of each node.
fn read(source: &str) -> Vec<(usize, String, String)> {
  let graph = ParsedGraph::parse(source.as_bytes()).unwrap_or_else(|error| panic!("{source:?}: {error:?}"));
  graph.nodes().iter().map(summary).collect()
}

fn summary(node: &ParsedNode) -> (usize, String, String) {
  (node.line(), node.node().id().to_string(), node.node().display_name().to_owned())
}

fn node(line: usize, id: &str, shown: &str) -> (usize, String, String) {
  (line, id.to_owned(), shown.to_owned())
}

/// The name to show of the only node of the file.
fn label_of(value: &str) -> String {
  let nodes = read(&format!("digraph G {{ a [label=\"{value}\"] }}"));
  assert_eq!(nodes.len(), 1, "{value:?}");
  nodes[0].2.clone()
}

#[test]
fn nodes_keep_their_order_lines_and_labels() {
  let source = r#"// Release workflow
digraph release {
  start [label="Start"]
  write_code [
    label="Write \"hello\" // not a comment"
  ];
  review [label=""]  /* the label falls back to the id */
  done
}
"#;
  let expected = [
    node(3, "start", "Start"),
    node(4, "write_code", "Write \"hello\" // not a comment"),
    node(7, "review", "review"),
    node(8, "done", "done"),
  ];
  assert_eq!(read(source), expected);
}

#[test]
fn an_empty_label_is_the_same_as_no_label() {
  let graph = ParsedGraph::parse(b"digraph G { a [label=\"\"] b }").expect("the file is valid");
  assert!(graph.nodes().iter().all(|node| node.node().label().is_none()));
}

#[test]
fn a_graph_can_have_no_nodes() {
  assert_eq!(read("digraph G {}"), []);
}

#[test]
fn a_repeated_node_is_kept() {
  assert_eq!(read("digraph G { a; a [label=\"A\"] }"), [node(1, "a", "a"), node(1, "a", "A")]);
}

#[test]
fn the_four_escapes_are_resolved() {
  assert_eq!(label_of(r#"\"\n\t\\"#), "\"\n\t\\");
}

#[test]
fn a_backslash_escapes_only_the_next_character() {
  assert_eq!(label_of(r"\\n"), "\\n");
  assert_eq!(label_of(r"a\\"), "a\\");
}

#[test]
fn comment_marks_in_a_string_are_ordinary_characters() {
  for value in ["https://example.org", "/*", "*/", "/* x */", "// x", "a//", "/", "//"] {
    assert_eq!(label_of(value), value);
  }
}

#[test]
fn a_line_break_in_a_string_is_kept_and_counted() {
  assert_eq!(read("digraph G { a [label=\"x\ny\"]\nb }"), [node(1, "a", "x\ny"), node(3, "b", "b")]);
}

#[test]
fn a_string_can_hold_text_that_is_not_ascii() {
  assert_eq!(label_of("承認"), "承認");
}

#[test]
fn a_comment_separates_words_like_a_blank() {
  assert_eq!(read("digraph G { a/**/b }"), [node(1, "a", "a"), node(1, "b", "b")]);
  assert_eq!(read("digraph/**/G{a//\nb}"), [node(1, "a", "a"), node(2, "b", "b")]);
}

#[test]
fn a_block_comment_ends_at_the_first_end_mark() {
  assert_eq!(read("digraph G { /* /* */ a /***/ b /*/ c */ d }").len(), 3);
}

#[test]
fn comment_marks_in_a_comment_start_nothing() {
  assert_eq!(read("digraph G { // /*\na /* // */ b /* \" */ }"), [node(2, "a", "a"), node(2, "b", "b")]);
}

#[test]
fn a_comment_is_not_checked_as_utf_8() {
  let graph = ParsedGraph::parse(b"digraph G { a /* \xff */ // \xfe\n }").expect("the file is valid");
  assert_eq!(graph.nodes().len(), 1);
}

#[test]
fn blanks_and_comments_can_surround_the_graph() {
  assert_eq!(read("\r\n\t/* a */ // b\ndigraph G { a } // the end").len(), 1);
}

#[test]
fn only_a_line_feed_starts_a_line() {
  assert_eq!(read("digraph G {\r\na\r\r\nb\r}"), [node(2, "a", "a"), node(3, "b", "b")]);
}

#[test]
fn a_semicolon_after_a_statement_is_optional() {
  let without = read("digraph G { a b [label=\"B\"] c }");
  assert_eq!(read("digraph G { a; b [label=\"B\"]; c; }"), without);
}

#[test]
fn only_the_lowercase_spelling_of_a_word_is_reserved() {
  assert_eq!(read("digraph GRAPH { Node Edge STRICT nodes _digraph }").len(), 5);
}
