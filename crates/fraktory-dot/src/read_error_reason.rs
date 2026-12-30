use alloc::string::String;

use fraktory_domain::attractor::{ParseNodeIdError, ParseShapeError};

/// Why a DOT file was rejected.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReadErrorReason {
  /// The file holds a `graph`, not a `digraph`.
  UndirectedGraph,
  /// The file starts with `strict`.
  StrictGraph,
  /// A second graph follows the first one.
  MultipleGraphs,
  /// `--` joins two nodes.
  UndirectedEdge,
  /// A `subgraph` or a `{` stands where a statement or an end of an edge is needed.
  Subgraph,
  /// A `node [...]` or `edge [...]` block sets defaults.
  DefaultBlock,
  /// A `graph [...]` block or a `key = value` statement sets an attribute of the graph.
  GraphAttribute,
  /// One statement joins more than two nodes. The line is the one of the second `->`.
  ChainedEdge,
  /// The value of an attribute is not in quotes.
  UnquotedValue,
  /// The value of an attribute is an HTML label.
  HtmlLabel,
  /// A `/*` has no `*/`. The line is the one of the `/*`.
  UnterminatedComment,
  /// A quoted string has no closing quote. The line is the one of the opening quote.
  UnterminatedString,
  /// A backslash in a quoted string is not followed by `"`, `n`, `t`, or `\`.
  InvalidEscape,
  /// A quoted string is not UTF-8. The line is the one of the opening quote.
  InvalidUtf8,
  /// A character that starts no token.
  UnexpectedCharacter,
  /// A token that the grammar does not allow at its place.
  UnexpectedToken,
  /// The file ends too early. The line is the one of the bracket or brace that is still open, or else the last line.
  UnexpectedEnd,
  /// A reserved word stands where a name is needed.
  ReservedWord,
  /// The name of the graph is not an identifier.
  InvalidGraphName,
  /// The word is not a node identifier.
  InvalidNodeId(ParseNodeIdError),
  /// No comma separates an attribute from the one before it.
  MissingComma,
  /// The statement cannot have an attribute with this name.
  UnsupportedAttribute {
    /// The name.
    name: String,
  },
  /// The statement has two attributes with this name.
  DuplicateAttribute {
    /// The name.
    name: String,
  },
  /// The value of `shape` is not in the table of shapes. The line is the one of the name.
  InvalidShape(ParseShapeError),
}
