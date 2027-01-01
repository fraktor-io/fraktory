//! Checks the rules of the reference model `models/attractor/dot.qnt` against `ParsedGraph::parse`.
//!
//! The driver writes the statements that the model chose as a DOT file, reads the file, and compares the nodes, the
//! edges, or the first error with the model.

use core::{fmt, result};

use fraktory_domain::attractor::NodeId;
use fraktory_dot::{ParsedEdge, ParsedGraph, ParsedNode, ReadError, ReadErrorReason};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// A value that `{:#?}` keeps on one line, so that the first differing line names the state field.
#[derive(Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct OneLine<T>(T);

impl<T: fmt::Debug> fmt::Debug for OneLine<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
struct ModelAttribute {
  line: i64,
  name: String,
  value: String,
}

#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", content = "value")]
enum ModelStatement {
  NodeStatement { line: i64, id: String, attributes: Vec<ModelAttribute> },
  EdgeStatement { line: i64, from: String, to: String, attributes: Vec<ModelAttribute> },
}

/// A node as the model spells it. An empty label means no label.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct ModelNode {
  line: i64,
  id: String,
  label: String,
  shape: String,
  handler: String,
}

/// An edge as the model spells it. An empty label means no label.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct ModelEdge {
  line: i64,
  from: String,
  to: String,
  label: String,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", content = "value")]
enum ModelReason {
  NoReason,
  UnsupportedSyntax,
  UnsupportedAttribute(String),
  DuplicateAttribute(String),
  InvalidShape(String),
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
struct ModelReadError {
  line: i64,
  reason: ModelReason,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag")]
enum ModelOutcome {
  Untried,
  Read,
  Rejected,
}

/// The model state.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct DotState {
  given_statements: OneLine<Vec<ModelStatement>>,
  given_syntax_line: i64,
  outcome: ModelOutcome,
  read_nodes: OneLine<Vec<ModelNode>>,
  read_edges: OneLine<Vec<ModelEdge>>,
  read_error: OneLine<ModelReadError>,
}

/// The statements given last, and what the file that holds them gave.
struct ReadFile {
  statements: Vec<ModelStatement>,
  syntax_line: i64,
  result: result::Result<ParsedGraph, ReadError>,
}

struct DotDriver {
  read: Option<ReadFile>,
}

/// Syntax that is not supported. The model only knows its line.
const UNSUPPORTED_SYNTAX: [(&str, ReadErrorReason); 4] = [
  ("a -- b", ReadErrorReason::UndirectedEdge),
  ("subgraph S { a }", ReadErrorReason::Subgraph),
  ("node [label=\"A\"]", ReadErrorReason::DefaultBlock),
  ("a -> b -> a", ReadErrorReason::ChainedEdge),
];

/// The line of the statement at `position`, as `statementLine` of the model gives it.
const fn statement_line(position: i64) -> i64 {
  2 + 3 * position
}

/// Writes the statements as a file, where each statement and each attribute is on its own line. A statement takes three
/// lines.
fn dot_source(statements: &[ModelStatement], syntax: Option<&str>) -> String {
  let mut lines = vec!["digraph G {".to_owned()];
  for statement in statements {
    let (head, attributes) = match statement {
      | ModelStatement::NodeStatement { id, attributes, .. } => (id.clone(), attributes),
      | ModelStatement::EdgeStatement { from, to, attributes, .. } => (format!("{from} -> {to}"), attributes),
    };
    let open = if attributes.is_empty() { "" } else { " [" };
    lines.push(format!("{head}{open}"));
    for position in 0..2 {
      lines.push(attributes.get(position).map_or_else(String::new, |attribute| {
        let end = if position + 1 == attributes.len() { "]" } else { "," };
        format!("{}=\"{}\"{end}", attribute.name, attribute.value)
      }));
    }
  }
  lines.extend(syntax.map(str::to_owned));
  lines.push("}".to_owned());
  lines.join("\n")
}

fn model_node(parsed: &ParsedNode) -> Result<ModelNode> {
  let node = parsed.node();
  Ok(ModelNode {
    line: i64::try_from(parsed.line())?,
    id: node.id().to_string(),
    label: node.label().map(ToString::to_string).unwrap_or_default(),
    shape: node.shape().to_string(),
    handler: node.handler().to_string(),
  })
}

fn model_edge(parsed: &ParsedEdge) -> Result<ModelEdge> {
  let edge = parsed.edge();
  Ok(ModelEdge {
    line: i64::try_from(parsed.line())?,
    from: edge.from().to_string(),
    to: edge.to().to_string(),
    label: edge.label().map(ToString::to_string).unwrap_or_default(),
  })
}

fn attributes_of(statement: &ModelStatement) -> &[ModelAttribute] {
  match statement {
    | ModelStatement::NodeStatement { attributes, .. } | ModelStatement::EdgeStatement { attributes, .. } => attributes,
  }
}

/// The error as the model spells it. The production error holds no value for a shape, so the driver takes the value
/// that it wrote on the reported line.
fn model_error(file: &ReadFile, error: &ReadError) -> Result<ModelReadError> {
  let line = i64::try_from(error.line())?;
  let reason = match error.reason() {
    | ReadErrorReason::UnsupportedAttribute { name } => ModelReason::UnsupportedAttribute(name.clone()),
    | ReadErrorReason::DuplicateAttribute { name } => ModelReason::DuplicateAttribute(name.clone()),
    | ReadErrorReason::InvalidShape(_) => {
      let written = file.statements.iter().flat_map(attributes_of).find(|attribute| attribute.line == line);
      let value = written.ok_or_else(|| anyhow::anyhow!("no attribute on line {line}"))?.value.clone();
      ModelReason::InvalidShape(value)
    },
    | reason => {
      let (_, expected) = unsupported_syntax(&file.statements);
      anyhow::ensure!(reason == expected, "unexpected reason: {reason:?}, not {expected:?}");
      ModelReason::UnsupportedSyntax
    },
  };
  Ok(ModelReadError { line, reason })
}

/// A different syntax for each number of statements before it.
const fn unsupported_syntax(statements: &[ModelStatement]) -> &'static (&'static str, ReadErrorReason) {
  &UNSUPPORTED_SYNTAX[statements.len() % UNSUPPORTED_SYNTAX.len()]
}

impl State<DotDriver> for DotState {
  fn from_driver(driver: &DotDriver) -> Result<Self> {
    let mut state = Self {
      given_statements: OneLine(Vec::new()),
      given_syntax_line: 0,
      outcome: ModelOutcome::Untried,
      read_nodes: OneLine(Vec::new()),
      read_edges: OneLine(Vec::new()),
      read_error: OneLine(ModelReadError { line: 0, reason: ModelReason::NoReason }),
    };
    if let Some(file) = &driver.read {
      state.given_statements = OneLine(file.statements.clone());
      state.given_syntax_line = file.syntax_line;
      match &file.result {
        | Ok(graph) => {
          state.outcome = ModelOutcome::Read;
          state.read_nodes = OneLine(graph.nodes().iter().map(model_node).collect::<Result<_>>()?);
          state.read_edges = OneLine(graph.edges().iter().map(model_edge).collect::<Result<_>>()?);
        },
        | Err(error) => {
          state.outcome = ModelOutcome::Rejected;
          state.read_error = OneLine(model_error(file, error)?);
        },
      }
    }
    Ok(state)
  }
}

/// What the model chose for one statement, in the order of `sampleStatement`.
struct Sample {
  is_edge: bool,
  id: String,
  target: String,
  count: i64,
  attributes: [(String, String); 2],
}

/// The id that the model chose. An id that `NodeId` refuses is a fault of the model, not a syntax error of the file.
// mutate-model の照合器は、エラーの文の目印 `driver parse failed: action=<action>` で、driver の変換の失敗（項目 parse）と
// action を見分ける。
fn node_id(text: &str) -> Result<String> {
  let id =
    NodeId::parse(text).map_err(|error| anyhow::anyhow!("driver parse failed: action=read {text:?} -> {error:?}"))?;
  Ok(id.to_string())
}

/// The statement that `sampleStatement` of the model gives at `position`.
fn sample_statement(position: i64, sample: Sample) -> Result<ModelStatement> {
  let line = statement_line(position);
  let count = usize::try_from(sample.count)
    .map_err(|error| anyhow::anyhow!("driver parse failed: action=read count={}: {error}", sample.count))?;
  let id = node_id(&sample.id)?;
  let attributes = (line + 1..)
    .zip(sample.attributes)
    .take(count)
    .map(|(line, (name, value))| ModelAttribute { line, name, value })
    .collect();
  Ok(if sample.is_edge {
    ModelStatement::EdgeStatement { line, from: id, to: node_id(&sample.target)?, attributes }
  } else {
    ModelStatement::NodeStatement { line, id, attributes }
  })
}

fn read_file(samples: [Sample; 3], statement_count: i64, has_syntax_error: bool) -> Result<ReadFile> {
  let statements = (0..statement_count)
    .zip(samples)
    .map(|(position, sample)| sample_statement(position, sample))
    .collect::<Result<Vec<_>>>()?;
  let syntax = has_syntax_error.then(|| unsupported_syntax(&statements).0);
  let source = dot_source(&statements, syntax);
  let syntax_line = if has_syntax_error { statement_line(statement_count) } else { 0 };
  Ok(ReadFile { result: ParsedGraph::parse(source.as_bytes()), statements, syntax_line })
}

impl Driver for DotDriver {
  type State = DotState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => self.read = None,
      read(
        statement_count: i64,
        has_syntax_error: bool,
        is_edge1: bool,
        is_edge2: bool,
        is_edge3: bool,
        id1: String,
        id2: String,
        id3: String,
        to1: String,
        to2: String,
        to3: String,
        count1: i64,
        count2: i64,
        count3: i64,
        first1: (String, String),
        first2: (String, String),
        first3: (String, String),
        second1: (String, String),
        second2: (String, String),
        second3: (String, String)
      ) => {
        let samples = [
          Sample { is_edge: is_edge1, id: id1, target: to1, count: count1, attributes: [first1, second1] },
          Sample { is_edge: is_edge2, id: id2, target: to2, count: count2, attributes: [first2, second2] },
          Sample { is_edge: is_edge3, id: id3, target: to3, count: count3, attributes: [first3, second3] },
        ];
        self.read = Some(read_file(samples, statement_count, has_syntax_error)?);
      },
    })
  }
}

#[quint_run(spec = "../../models/attractor/dot.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn dot_matches_model() -> impl Driver {
  DotDriver { read: None }
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/attractor/dot.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn dot_matches_model_with_random_seed() -> impl Driver {
  DotDriver { read: None }
}
