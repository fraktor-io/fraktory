//! Files that `ParsedGraph::parse` rejects, with the line and the reason.

use fraktory_domain::attractor::{ParseNodeIdError, ParseShapeError};
use fraktory_dot::{
  ParsedGraph,
  ReadErrorReason::{self, *},
};

fn assert_rejected(source: &[u8], line: usize, reason: &ReadErrorReason) {
  let shown = String::from_utf8_lossy(source);
  let error = ParsedGraph::parse(source).expect_err(&shown);
  assert_eq!((error.line(), error.reason()), (line, reason), "{shown}");
}

fn assert_all_rejected(cases: &[(&str, usize, ReadErrorReason)]) {
  for (source, line, reason) in cases {
    assert_rejected(source.as_bytes(), *line, reason);
  }
}

fn unsupported(name: &str) -> ReadErrorReason {
  UnsupportedAttribute { name: name.to_owned() }
}

fn duplicate(name: &str) -> ReadErrorReason {
  DuplicateAttribute { name: name.to_owned() }
}

#[test]
fn an_unterminated_string_is_reported_where_it_starts() {
  assert_all_rejected(&[
    ("digraph G {\na [label=\"x\n\n", 2, UnterminatedString),
    ("digraph G { a [label=\"", 1, UnterminatedString),
    ("digraph G { a [label=\"x\\\"", 1, UnterminatedString),
    ("digraph G {\na [label=\"x\n\\", 2, UnterminatedString),
  ]);
}

#[test]
fn an_unterminated_comment_is_reported_where_it_starts() {
  assert_all_rejected(&[
    ("digraph G {\n/* a\n\n}", 2, UnterminatedComment),
    ("\n\n/*/", 3, UnterminatedComment),
    ("/*", 1, UnterminatedComment),
    ("digraph G { }\n/* a", 2, UnterminatedComment),
  ]);
}

#[test]
fn an_unknown_escape_is_reported_at_its_backslash() {
  for escape in ["q", "r", "N", "/", "'", "0", "\n"] {
    let source = format!("digraph G {{\na [label=\"x\ny\\{escape}\"] }}");
    assert_rejected(source.as_bytes(), 3, &InvalidEscape);
  }
}

#[test]
fn a_string_that_is_not_utf_8_is_reported_where_it_starts() {
  assert_rejected(b"digraph G {\na [label=\"x\n\xff\"] }", 2, &InvalidUtf8);
}

#[test]
fn a_character_that_starts_no_token_is_rejected() {
  for character in ["@", "#", "/", "-", ":", "+", "<", "'", "\u{b}", "\u{feff}", "é"] {
    let source = format!("digraph G {{\na\n{character} b }}");
    assert_rejected(source.as_bytes(), 3, &UnexpectedCharacter);
  }
  assert_all_rejected(&[
    ("\u{feff}digraph G { }", 1, UnexpectedCharacter),
    ("digraph G {\na -/**/> b }", 2, UnexpectedCharacter),
    ("digraph G { a\n:port }", 2, UnexpectedCharacter),
    ("digraph G { a -", 1, UnexpectedCharacter),
  ]);
}

#[test]
fn a_file_that_ends_too_early_is_reported_at_the_open_bracket_or_brace() {
  assert_all_rejected(&[
    ("", 1, UnexpectedEnd),
    ("\n// a\n", 3, UnexpectedEnd),
    ("digraph\n", 2, UnexpectedEnd),
    ("digraph G\n\n", 3, UnexpectedEnd),
    ("digraph G\n{\n", 2, UnexpectedEnd),
    ("digraph G\n{\na\n;\n", 2, UnexpectedEnd),
    ("digraph G {\na\n[\n", 3, UnexpectedEnd),
    ("digraph G {\na\n[\nlabel\n", 3, UnexpectedEnd),
    ("digraph G {\na\n[\nlabel=\n", 3, UnexpectedEnd),
    ("digraph G {\na\n[\nlabel=\"A\"\n", 3, UnexpectedEnd),
    ("digraph G {\na\n[\nlabel=\"A\",\n", 3, UnexpectedEnd),
    ("digraph G {\na -> b\n[\na.\n", 3, UnexpectedEnd),
    ("digraph G {\na -> b\n", 1, UnexpectedEnd),
    ("digraph G {\na\n->\n\n", 5, UnexpectedEnd),
  ]);
}

#[test]
fn a_token_out_of_place_is_rejected() {
  assert_all_rejected(&[
    ("Digraph G {", 1, UnexpectedToken),
    ("{", 1, UnexpectedToken),
    ("subgraph G {", 1, UnexpectedToken),
    ("node G {", 1, UnexpectedToken),
    ("edge G {", 1, UnexpectedToken),
    ("digraph\n{", 2, UnexpectedToken),
    ("digraph \"G\" {", 1, UnexpectedToken),
    ("digraph G\nH {", 2, UnexpectedToken),
    ("digraph G {\n; }", 2, UnexpectedToken),
    ("digraph G { a;\n; }", 2, UnexpectedToken),
    ("digraph G {\n\"a\" }", 2, UnexpectedToken),
    ("digraph G { a\n. b }", 2, UnexpectedToken),
    ("digraph G { a [\n] }", 2, UnexpectedToken),
    ("digraph G { a [label=\"A\",\n] }", 2, UnexpectedToken),
    ("digraph G { a [label=\"A\"]\n[label=\"B\"] }", 2, UnexpectedToken),
    ("digraph G { a [label\n\"A\"] }", 2, UnexpectedToken),
    ("digraph G { a [\n=\"A\"] }", 2, UnexpectedToken),
    ("digraph G { a [label=\n] }", 2, UnexpectedToken),
    ("digraph G { a [label=\"A\"\n; ] }", 2, UnexpectedToken),
    ("digraph G { a [label=\n, ] }", 2, UnexpectedToken),
    ("digraph G { a [label=\n; ] }", 2, UnexpectedToken),
    ("digraph G { a [label=\n} }", 2, UnexpectedToken),
    ("digraph G { a [\n.a=\"x\"] }", 2, UnexpectedToken),
    ("digraph G { a [a.\n.b=\"x\"] }", 2, UnexpectedToken),
    ("digraph G { a [a.\n=\"x\"] }", 2, UnexpectedToken),
    ("digraph G { a\n.b = \"x\" }", 2, UnexpectedToken),
    ("digraph G { a [label=\"A\"]\n-> b }", 2, UnexpectedToken),
    ("digraph G {\n-> b }", 2, UnexpectedToken),
    ("digraph G { a ->\n}", 2, UnexpectedToken),
    ("digraph G { a ->\n; }", 2, UnexpectedToken),
    ("digraph G { a ->\n[label=\"A\"] }", 2, UnexpectedToken),
    ("digraph G { a ->\n\"b\" }", 2, UnexpectedToken),
    ("digraph G { a -> b [\n] }", 2, UnexpectedToken),
  ]);
}

#[test]
fn a_token_after_the_graph_is_rejected() {
  for token in ["a", ";", "{", "}", "subgraph"] {
    assert_rejected(format!("digraph G {{ }}\n{token}").as_bytes(), 2, &UnexpectedToken);
  }
}

#[test]
fn a_reserved_word_is_not_a_name() {
  for word in ["digraph", "graph", "strict", "subgraph", "node", "edge"] {
    assert_rejected(format!("digraph\n{word} {{ }}").as_bytes(), 2, &ReservedWord);
    assert_rejected(format!("digraph G {{ a [\n{word}=\"A\"] }}").as_bytes(), 2, &ReservedWord);
  }
  for word in ["digraph", "graph", "strict", "node", "edge"] {
    for rest in ["}", "; }", "-> a }", "= \"x\" }", "@"] {
      assert_rejected(format!("digraph G {{\n{word}\n{rest}").as_bytes(), 2, &ReservedWord);
    }
    assert_rejected(format!("digraph G {{ a ->\n{word} }}").as_bytes(), 2, &ReservedWord);
  }
  for word in ["digraph", "strict"] {
    assert_rejected(format!("digraph G {{\n{word} [label=\"A\"] }}").as_bytes(), 2, &ReservedWord);
  }
  assert_rejected(b"digraph G { a [a.\nnode=\"x\"] }", 2, &ReservedWord);
}

#[test]
fn a_name_does_not_start_with_a_digit() {
  assert_all_rejected(&[
    ("digraph\n1abc { }", 2, InvalidGraphName),
    ("digraph G {\n1abc }", 2, InvalidNodeId(ParseNodeIdError::InvalidStart)),
    ("digraph G {\n1abc -> a }", 2, InvalidNodeId(ParseNodeIdError::InvalidStart)),
    ("digraph G { a ->\n1abc }", 2, InvalidNodeId(ParseNodeIdError::InvalidStart)),
  ]);
}

// [utest->req~attractor-dot-attribute-commas~1]
#[test]
fn attributes_need_a_comma_between_them() {
  assert_all_rejected(&[
    ("digraph G { a [label=\"A\"\nlabel=\"B\"] }", 2, MissingComma),
    ("digraph G { a [\nprompt=\"x\"\nlabel=\"B\"] }", 3, MissingComma),
  ]);
}

#[test]
fn an_unknown_attribute_is_reported_at_its_name() {
  assert_all_rejected(&[
    ("digraph G { a [\nprompt\n=\n\"x\"] }", 2, unsupported("prompt")),
    ("digraph G { a [\nLabel=\"x\"] }", 2, unsupported("Label")),
    ("digraph G { a [\nlabel_=\"x\"] }", 2, unsupported("label_")),
    ("digraph G { a [\na.b=\"x\"] }", 2, unsupported("a.b")),
    ("digraph G { a [\na\n.\nb.label=\"x\"] }", 2, unsupported("a.b.label")),
    ("digraph G { a -> b [\nshape=\"box\"] }", 2, unsupported("shape")),
    ("digraph G { a -> b [\ntype=\"tool\"] }", 2, unsupported("type")),
    ("digraph G { a -> b [\nweight=\"1\"] }", 2, unsupported("weight")),
  ]);
}

#[test]
fn a_repeated_attribute_is_reported_at_the_second_name() {
  assert_all_rejected(&[
    ("digraph G { a [label=\"A\",\nlabel=\"B\"] }", 2, duplicate("label")),
    ("digraph G { a [label=\"\",\nlabel=\"A\"] }", 2, duplicate("label")),
    ("digraph G { a [shape=\"star\",\nshape=\"box\"] }", 2, duplicate("shape")),
    ("digraph G { a [type=\"\",\ntype=\"\"] }", 2, duplicate("type")),
    ("digraph G { a -> b [label=\"A\",\nlabel=\"A\"] }", 2, duplicate("label")),
  ]);
}

#[test]
fn the_problems_of_attributes_are_reported_in_the_written_order() {
  assert_all_rejected(&[
    ("digraph G { a [label=\"A\",\nprompt=\"x\",\nlabel=\"B\"] }", 2, unsupported("prompt")),
    ("digraph G { a [label=\"A\",\nlabel=\"B\",\nprompt=\"x\"] }", 2, duplicate("label")),
  ]);
}

#[test]
fn a_problem_of_an_earlier_statement_comes_before_a_syntax_error() {
  for rest in ["b [", "@", "\"", "/*", "; @", "} a", "} @", "}} "] {
    let source = format!("digraph G {{\na [prompt=\"x\"]\n{rest}");
    assert_rejected(source.as_bytes(), 2, &unsupported("prompt"));
  }
}

#[test]
fn a_syntax_error_comes_first_within_a_statement() {
  assert_rejected(b"digraph G { a [prompt=\"x\",\nb \"y\"] }", 2, &UnexpectedToken);
}

#[test]
fn a_value_that_is_not_a_shape_is_reported_at_the_name() {
  assert_all_rejected(&[
    ("digraph G { a [\nshape\n=\n\"star\"] }", 2, InvalidShape(ParseShapeError::UnlistedName)),
    ("digraph G { a [\nshape=\"Box\"] }", 2, InvalidShape(ParseShapeError::UnlistedName)),
    ("digraph G { a [\nshape=\"\"] }", 2, InvalidShape(ParseShapeError::Empty)),
  ]);
}

#[test]
fn the_names_are_checked_before_the_shape() {
  assert_all_rejected(&[
    ("digraph G { a [\nshape=\"star\",\nprompt=\"x\"\n] }", 3, unsupported("prompt")),
    ("digraph G { a [\nshape=\"star\",\nlabel=\"\",\nlabel=\"\"\n] }", 4, duplicate("label")),
  ]);
}

// [utest->req~attractor-dot-single-digraph~1]
#[test]
fn only_one_directed_graph_is_supported() {
  assert_all_rejected(&[
    ("\ngraph G {", 2, UndirectedGraph),
    ("\nstrict digraph G {", 2, StrictGraph),
    ("\nstrict graph G {", 2, StrictGraph),
    ("digraph G { }\ndigraph H { }", 2, MultipleGraphs),
    ("digraph G { }\ngraph H { }", 2, MultipleGraphs),
    ("digraph G { }\nstrict digraph H { }", 2, MultipleGraphs),
  ]);
}

// [utest->req~attractor-dot-directed-edges-only~1]
#[test]
fn an_undirected_or_chained_edge_is_reported_at_its_operator() {
  assert_all_rejected(&[
    ("digraph G { a\n-- b }", 2, UndirectedEdge),
    ("digraph G { a\n-- b\n-> c }", 2, UndirectedEdge),
    ("digraph G { a -> b\n-- c }", 2, UndirectedEdge),
    ("digraph G { a\n-> b\n-> c }", 3, ChainedEdge),
    ("digraph G { a -> b\n-> c\n-- d }", 2, ChainedEdge),
  ]);
}

#[test]
fn a_subgraph_is_reported_where_it_starts() {
  assert_all_rejected(&[
    ("digraph G {\nsubgraph S { a } }", 2, Subgraph),
    ("digraph G {\nsubgraph { a } }", 2, Subgraph),
    ("digraph G {\n{ a } }", 2, Subgraph),
    ("digraph G { a ->\nsubgraph S { b } }", 2, Subgraph),
    ("digraph G { a ->\n{ b } }", 2, Subgraph),
  ]);
}

#[test]
fn defaults_and_graph_attributes_are_reported_at_their_first_word() {
  assert_all_rejected(&[
    ("digraph G {\nnode\n[shape=\"box\"] }", 2, DefaultBlock),
    ("digraph G {\nedge\n[label=\"A\"] }", 2, DefaultBlock),
    ("digraph G {\ngraph\n[goal=\"A\"] }", 2, GraphAttribute),
    ("digraph G {\nrankdir\n= LR }", 2, GraphAttribute),
    ("digraph G {\nlabel\n= \"A\" }", 2, GraphAttribute),
  ]);
}

#[test]
fn a_value_without_quotes_is_reported_where_it_starts() {
  for value in ["box", "-1", "900s", "true", "node", "1.5", "--", "{", "[", "=", ".", "@", "/", "é"] {
    let source = format!("digraph G {{ a [\nshape= // x\n/* \n */ {value}] }}");
    assert_rejected(source.as_bytes(), 4, &UnquotedValue);
  }
  assert_all_rejected(&[
    ("digraph G { a [label=\n<b>] }", 2, HtmlLabel),
    ("digraph G { a -> b [weight=\n1] }", 2, UnquotedValue),
    ("digraph G { a [label=\n/* x", 2, UnterminatedComment),
  ]);
}

#[test]
fn a_problem_of_an_edge_comes_before_a_later_problem() {
  assert_all_rejected(&[
    ("digraph G { a -> b [\nprompt=\"x\"]\na [\nshape=\"star\"]\na -- b }", 2, unsupported("prompt")),
    ("digraph G { a -> b\na [\nshape=\"star\"]\na -- b }", 3, InvalidShape(ParseShapeError::UnlistedName)),
  ]);
}
