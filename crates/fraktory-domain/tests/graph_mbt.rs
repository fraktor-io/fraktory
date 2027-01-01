//! Checks the rules of the reference model `models/attractor/graph.qnt` against the production functions.
//!
//! - Defaults of a node: `Node::new`, `Node::label`, `Node::display_name`, `Node::shape`, `Node::handler`
//! - Building a graph, or reporting every reason in order: `Graph::new`, `Graph::nodes`, `Graph::edges`

use core::{fmt, result};

use fraktory_domain::attractor::handler::HandlerType;
use fraktory_domain::attractor::label::{EdgeLabel, NodeLabel};
use fraktory_domain::attractor::{Edge, Graph, GraphError, Node, NodeId, Shape};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// A list that `{:#?}` keeps on one line.
///
/// mutate-model reads the first differing item from the first removed line of the form `<name>:`. A list spread over
/// several lines would make it read a field of an element, such as `id`, instead of the state field.
#[derive(Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct OneLine<T>(Vec<T>);

impl<T: fmt::Debug> fmt::Debug for OneLine<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

/// A node as the model spells it. An empty label means no label.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
struct ModelNode {
  id: String,
  label: String,
}

/// An edge as the model spells it. An empty label means no label.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
struct ModelEdge {
  from: String,
  to: String,
  label: String,
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag", content = "value")]
enum ModelGraphError {
  DuplicateNode(String),
  MissingSource(ModelEdge),
  MissingTarget(ModelEdge),
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag")]
enum ModelOutcome {
  Untried,
  Built,
  Rejected,
}

/// The model state. The field order is the order in which mutate-model picks "the first field that differs".
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct GraphState {
  given_shape: String,
  given_type: String,
  node_id: String,
  node_label: String,
  node_display_name: String,
  node_shape: String,
  node_handler: String,
  graph_tried: bool,
  given_nodes: OneLine<ModelNode>,
  given_edges: OneLine<ModelEdge>,
  outcome: ModelOutcome,
  graph_nodes: OneLine<ModelNode>,
  graph_edges: OneLine<ModelEdge>,
  graph_errors: OneLine<ModelGraphError>,
}

/// The attributes given to `Node::new` last, and the node it returned.
struct CreatedNode {
  given_shape: String,
  given_type: String,
  node: Node,
}

/// The lists given to `Graph::new` last, and what it returned.
struct TriedGraph {
  given_nodes: Vec<Node>,
  given_edges: Vec<Edge>,
  result: result::Result<Graph, Vec<GraphError>>,
}

struct GraphDriver {
  created: Option<CreatedNode>,
  tried: Option<TriedGraph>,
}

impl GraphDriver {
  // init の前の状態を Default で作らず、モデルの「まだ作っていない」に合わせる。
  const fn untried() -> Self {
    Self { created: None, tried: None }
  }
}

fn model_node(node: &Node) -> ModelNode {
  ModelNode { id: node.id().to_string(), label: node.label().map(ToString::to_string).unwrap_or_default() }
}

fn model_edge(edge: &Edge) -> ModelEdge {
  ModelEdge {
    from: edge.from().to_string(),
    to: edge.to().to_string(),
    label: edge.label().map(ToString::to_string).unwrap_or_default(),
  }
}

fn model_error(error: &GraphError) -> ModelGraphError {
  match error {
    | GraphError::DuplicateNode(id) => ModelGraphError::DuplicateNode(id.to_string()),
    | GraphError::MissingSource(edge) => ModelGraphError::MissingSource(model_edge(edge)),
    | GraphError::MissingTarget(edge) => ModelGraphError::MissingTarget(model_edge(edge)),
  }
}

fn one_line<S, T>(items: &[S], convert: fn(&S) -> T) -> OneLine<T> {
  OneLine(items.iter().map(convert).collect())
}

impl State<GraphDriver> for GraphState {
  fn from_driver(driver: &GraphDriver) -> Result<Self> {
    let mut state = Self {
      given_shape: String::new(),
      given_type: String::new(),
      node_id: String::new(),
      node_label: String::new(),
      node_display_name: String::new(),
      node_shape: String::new(),
      node_handler: String::new(),
      graph_tried: driver.tried.is_some(),
      given_nodes: OneLine(Vec::new()),
      given_edges: OneLine(Vec::new()),
      outcome: ModelOutcome::Untried,
      graph_nodes: OneLine(Vec::new()),
      graph_edges: OneLine(Vec::new()),
      graph_errors: OneLine(Vec::new()),
    };
    if let Some(created) = &driver.created {
      let node = &created.node;
      state.given_shape.clone_from(&created.given_shape);
      state.given_type.clone_from(&created.given_type);
      state.node_id = node.id().to_string();
      state.node_label = node.label().map(ToString::to_string).unwrap_or_default();
      state.node_display_name = node.display_name().to_owned();
      state.node_shape = node.shape().to_string();
      state.node_handler = node.handler().to_string();
    }
    if let Some(tried) = &driver.tried {
      state.given_nodes = one_line(&tried.given_nodes, model_node);
      state.given_edges = one_line(&tried.given_edges, model_edge);
      match &tried.result {
        | Ok(graph) => {
          state.outcome = ModelOutcome::Built;
          state.graph_nodes = one_line(graph.nodes(), model_node);
          state.graph_edges = one_line(graph.edges(), model_edge);
        },
        | Err(errors) => {
          state.outcome = ModelOutcome::Rejected;
          state.graph_errors = one_line(errors, model_error);
        },
      }
    }
    Ok(state)
  }
}

/// Parses an attribute value of the model, where an empty text means that the attribute is not written.
// mutate-model の照合器は、エラーの文の目印 `driver parse failed: action=<action>` で、driver の変換の失敗（項目 parse）と
// action を見分ける。
fn attribute<T, E: fmt::Debug>(action: &str, text: &str, parse: fn(&str) -> result::Result<T, E>) -> Result<Option<T>> {
  if text.is_empty() {
    return Ok(None);
  }
  required(action, text, parse).map(Some)
}

fn required<T, E: fmt::Debug>(action: &str, text: &str, parse: fn(&str) -> result::Result<T, E>) -> Result<T> {
  parse(text).map_err(|error| anyhow::anyhow!("driver parse failed: action={action} {text:?} -> {error:?}"))
}

/// The shape and `type` of the node at each position. The model does not hold them for the nodes of a graph, so the
/// driver gives every position a different pair and checks that `Graph` keeps them.
const POSITION_ATTRIBUTES: [(&str, &str); 3] = [("Mdiamond", ""), ("hexagon", "custom.handler"), ("", "tool")];

fn graph_nodes(given: &[ModelNode]) -> Result<Vec<Node>> {
  let action = "createGraph";
  given
    .iter()
    .zip(POSITION_ATTRIBUTES)
    .map(|(node, (shape, handler_type))| {
      Ok(Node::new(
        required(action, &node.id, NodeId::parse)?,
        attribute(action, &node.label, NodeLabel::parse)?,
        attribute(action, shape, Shape::parse)?,
        attribute(action, handler_type, HandlerType::parse)?,
      ))
    })
    .collect()
}

fn graph_edges(given: &[ModelEdge]) -> Result<Vec<Edge>> {
  let action = "createGraph";
  given
    .iter()
    .map(|edge| {
      Ok(Edge::new(
        required(action, &edge.from, NodeId::parse)?,
        required(action, &edge.to, NodeId::parse)?,
        attribute(action, &edge.label, EdgeLabel::parse)?,
      ))
    })
    .collect()
}

fn try_graph(given_nodes: Vec<Node>, given_edges: Vec<Edge>) -> Result<TriedGraph> {
  let result = Graph::new(given_nodes.clone(), given_edges.clone());
  if let Ok(graph) = &result {
    anyhow::ensure!(graph.nodes() == given_nodes, "Graph::new changed the nodes: {given_nodes:?} -> {graph:?}");
    anyhow::ensure!(graph.edges() == given_edges, "Graph::new changed the edges: {given_edges:?} -> {graph:?}");
  }
  Ok(TriedGraph { given_nodes, given_edges, result })
}

/// The first `count` items, as the model's `slice(0, count)` takes them.
fn first<T, const N: usize>(items: [T; N], count: i64) -> Result<Vec<T>> {
  Ok(items.into_iter().take(usize::try_from(count)?).collect())
}

impl Driver for GraphDriver {
  type State = GraphState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::untried(),
      createNode(id: String, label_text: String, shape_text: String, type_text: String) => {
        let action = "createNode";
        let node = Node::new(
          required(action, &id, NodeId::parse)?,
          attribute(action, &label_text, NodeLabel::parse)?,
          attribute(action, &shape_text, Shape::parse)?,
          attribute(action, &type_text, HandlerType::parse)?,
        );
        self.created = Some(CreatedNode { given_shape: shape_text, given_type: type_text, node });
      },
      createGraph(
        node_count: i64,
        id1: String,
        id2: String,
        id3: String,
        label1: String,
        label2: String,
        label3: String,
        edge_count: i64,
        edge1: ModelEdge,
        edge2: ModelEdge
      ) => {
        let nodes = [
          ModelNode { id: id1, label: label1 },
          ModelNode { id: id2, label: label2 },
          ModelNode { id: id3, label: label3 },
        ];
        let nodes = graph_nodes(&first(nodes, node_count)?)?;
        let edges = graph_edges(&first([edge1, edge2], edge_count)?)?;
        self.tried = Some(try_graph(nodes, edges)?);
      },
    })
  }
}

#[quint_run(spec = "../../models/attractor/graph.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn graph_matches_model() -> impl Driver {
  GraphDriver::untried()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/attractor/graph.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn graph_matches_model_with_random_seed() -> impl Driver {
  GraphDriver::untried()
}

#[test]
fn a_differing_list_shows_the_state_field_name_on_its_line() {
  let mut state = GraphState::from_driver(&GraphDriver::untried()).expect("the state before any action is valid");
  state.graph_errors = OneLine(vec![ModelGraphError::DuplicateNode("a".to_owned())]);
  let shown = format!("{state:#?}");
  assert!(shown.lines().any(|line| line == r#"    graph_errors: [DuplicateNode("a")],"#), "{shown}");
}
