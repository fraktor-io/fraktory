//! Files that `ParsedGraph::parse` reads, and what it reads from them.

use fraktory_domain::attractor::handler::{BuiltInHandlerType, HandlerType};
use fraktory_domain::attractor::{Graph, GraphError, Node, Shape};
use fraktory_dot::{ParsedEdge, ParsedGraph, ParsedNode};

/// The baseline of the design. It uses everything that the reader supports.
const RELEASE: &str = r#"// Release workflow
digraph release {
  start [shape="Mdiamond", label="Start"]
  write_code [
    label="Write \"hello\" // not a comment",
    type="codergen"
  ];
  review [shape="hexagon", label=""]  /* the label falls back to the id */
  done [shape="Msquare"]

  start -> write_code
  write_code -> review;
  review -> done [label="Approve"]
  review -> write_code [label="Fix"]
}
"#;

/// The line, the identifier, and the name to show of each node.
fn read(source: &str) -> Vec<(usize, String, String)> {
  parse(source).nodes().iter().map(summary).collect()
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

fn parse(source: &str) -> ParsedGraph {
  ParsedGraph::parse(source.as_bytes()).unwrap_or_else(|error| panic!("{source:?}: {error:?}"))
}

/// The line, the two ends, and the label of each edge.
fn edges(source: &str) -> Vec<(usize, String, String, Option<String>)> {
  let summary = |parsed: &ParsedEdge| {
    let edge = parsed.edge();
    (parsed.line(), edge.from().to_string(), edge.to().to_string(), edge.label().map(ToString::to_string))
  };
  parse(source).edges().iter().map(summary).collect()
}

fn edge(line: usize, from: &str, to: &str, label: Option<&str>) -> (usize, String, String, Option<String>) {
  (line, from.to_owned(), to.to_owned(), label.map(str::to_owned))
}

/// The only node of the file.
fn only_node(attributes: &str) -> Node {
  let graph = parse(&format!("digraph G {{ a [{attributes}] }}"));
  assert_eq!(graph.nodes().len(), 1, "{attributes}");
  graph.nodes()[0].node().clone()
}

/// What `Graph::new` makes of the file.
fn checked(source: &str) -> Result<Graph, Vec<GraphError>> {
  let parsed = parse(source);
  Graph::new(
    parsed.nodes().iter().map(|node| node.node().clone()).collect(),
    parsed.edges().iter().map(|edge| edge.edge().clone()).collect(),
  )
}

// [utest->req~attractor-dot-multiline-attribute-block~1]
#[test]
fn nodes_keep_their_order_lines_and_labels() {
  let expected = [
    node(3, "start", "Start"),
    node(4, "write_code", "Write \"hello\" // not a comment"),
    node(8, "review", "review"),
    node(9, "done", "done"),
  ];
  assert_eq!(read(RELEASE), expected);
}

#[test]
fn edges_keep_their_order_lines_and_labels() {
  let expected = [
    edge(11, "start", "write_code", None),
    edge(12, "write_code", "review", None),
    edge(13, "review", "done", Some("Approve")),
    edge(14, "review", "write_code", Some("Fix")),
  ];
  assert_eq!(edges(RELEASE), expected);
}

#[test]
fn the_nodes_and_edges_of_a_consistent_file_form_a_graph() {
  let graph = checked(RELEASE).expect("the file is consistent");
  assert_eq!((graph.nodes().len(), graph.edges().len()), (4, 4));
}

#[test]
fn every_shape_of_the_table_is_read() {
  for shape in [
    Shape::Mdiamond,
    Shape::Msquare,
    Shape::Box,
    Shape::Hexagon,
    Shape::Diamond,
    Shape::Component,
    Shape::Tripleoctagon,
    Shape::Parallelogram,
    Shape::House,
  ] {
    let node = only_node(&format!("shape=\"{shape}\""));
    assert_eq!((node.shape(), node.handler()), (shape, &HandlerType::BuiltIn(shape.handler_type())));
  }
}

#[test]
fn a_node_without_a_shape_is_a_box() {
  assert_eq!(only_node("label=\"A\"").shape(), Shape::Box);
}

#[test]
fn a_written_type_is_the_handler() {
  let handler = |attributes: &str| only_node(attributes).handler().clone();
  assert_eq!(handler("shape=\"hexagon\", type=\"tool\""), HandlerType::BuiltIn(BuiltInHandlerType::Tool));
  assert_eq!(handler("type=\"my.handler\"").to_string(), "my.handler");
}

#[test]
fn an_empty_type_is_the_same_as_no_type() {
  assert_eq!(only_node("type=\"\", shape=\"hexagon\""), only_node("shape=\"hexagon\""));
}

#[test]
fn an_empty_edge_label_is_the_same_as_no_label() {
  assert_eq!(edges("digraph G { a -> b [label=\"\"] }"), [edge(1, "a", "b", None)]);
}

#[test]
fn the_line_of_an_edge_is_the_one_of_its_first_identifier() {
  assert_eq!(edges("digraph G {\na\n->\nb\n[label=\"x\"] }"), [edge(2, "a", "b", Some("x"))]);
}

#[test]
fn an_edge_needs_no_blank_around_its_operator() {
  assert_eq!(edges("digraph G { a->b;b/**/->/**/a }"), [edge(1, "a", "b", None), edge(1, "b", "a", None)]);
}

#[test]
fn equal_edges_are_kept() {
  assert_eq!(edges("digraph G { a -> b a -> b }").len(), 2);
}

#[test]
fn a_repeated_node_is_left_to_the_graph() {
  assert_eq!(read("digraph G { a; a }").len(), 2);
  let errors = checked("digraph G { a; a }").expect_err("the node is repeated");
  assert!(matches!(errors.as_slice(), [GraphError::DuplicateNode(id)] if id.as_str() == "a"), "{errors:?}");
}

#[test]
fn an_edge_does_not_add_the_nodes_that_it_names() {
  for (source, nodes) in [("digraph G { a; a -> b }", 1), ("digraph G { b; a -> b }", 1), ("digraph G { a -> a }", 0)] {
    assert_eq!((read(source).len(), edges(source).len()), (nodes, 1), "{source}");
  }
  let errors = |source: &str| checked(source).expect_err(source);
  assert!(matches!(errors("digraph G { a; a -> b }").as_slice(), [GraphError::MissingTarget(_)]));
  assert!(matches!(errors("digraph G { b; a -> b }").as_slice(), [GraphError::MissingSource(_)]));
  assert!(matches!(
    errors("digraph G { a -> a }").as_slice(),
    [GraphError::MissingSource(_), GraphError::MissingTarget(_)]
  ));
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

// [utest->req~attractor-dot-string-value~1]
#[test]
fn the_four_escapes_are_resolved() {
  assert_eq!(label_of(r#"\"\n\t\\"#), "\"\n\t\\");
}

#[test]
fn a_backslash_escapes_only_the_next_character() {
  assert_eq!(label_of(r"\\n"), "\\n");
  assert_eq!(label_of(r"a\\"), "a\\");
}

// [utest->req~attractor-dot-comments~1]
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

// [utest->req~attractor-dot-optional-semicolons~1]
#[test]
fn a_semicolon_after_a_statement_is_optional() {
  let without = read("digraph G { a b [label=\"B\"] c }");
  assert_eq!(read("digraph G { a; b [label=\"B\"]; c; }"), without);
}

#[test]
fn only_the_lowercase_spelling_of_a_word_is_reserved() {
  assert_eq!(read("digraph GRAPH { Node Edge STRICT nodes _digraph }").len(), 5);
}
