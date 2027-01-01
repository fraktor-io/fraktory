//! Checks the rules of the reference model `models/attractor/pipeline.qnt` against the production functions.
//!
//! `Pipeline::new` builds a pipeline or reports every reason in order. The driver also reads `Pipeline::graph`,
//! `Pipeline::start`, and `Pipeline::exit`.

use core::{fmt, result};

use fraktory_domain::attractor::handler::HandlerType;
use fraktory_domain::attractor::{Edge, GraphError, Node, NodeId, Pipeline, PipelineError, Shape};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// A list that `{:#?}` keeps on one line, so that a difference shows the name of the state field and not of an element.
#[derive(Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct OneLine<T>(Vec<T>);

impl<T: fmt::Debug> fmt::Debug for OneLine<T> {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

/// A shape as the model spells it. The model has only these three.
#[derive(Debug, Clone, Copy, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag")]
enum ModelShape {
  Mdiamond,
  Msquare,
  Box,
}

/// A node as the model spells it.
#[derive(Debug, Clone, Deserialize, PartialEq, Eq)]
struct ModelNode {
  id: String,
  shape: ModelShape,
}

/// An edge as the model spells it. The label is always empty, which means no label.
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
#[serde(tag = "tag", content = "value")]
enum ModelPipelineError {
  Graph(ModelGraphError),
  MissingStart,
  MultipleStarts(Vec<String>),
  MissingExit,
  MultipleExits(Vec<String>),
  UnreachableNode(String),
  StartHasIncoming(ModelEdge),
  ExitHasOutgoing(ModelEdge),
}

#[derive(Debug, Deserialize, PartialEq, Eq)]
#[serde(tag = "tag")]
enum ModelOutcome {
  Untried,
  Built,
  Rejected,
}

/// The model state.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct PipelineState {
  pipeline_tried: bool,
  given_nodes: OneLine<ModelNode>,
  given_edges: OneLine<ModelEdge>,
  pipeline_outcome: ModelOutcome,
  pipeline_nodes: OneLine<ModelNode>,
  pipeline_edges: OneLine<ModelEdge>,
  pipeline_start: String,
  pipeline_exit: String,
  pipeline_errors: OneLine<ModelPipelineError>,
}

/// The lists given to `Pipeline::new` last, and what it returned.
struct TriedPipeline {
  given_nodes: Vec<Node>,
  given_edges: Vec<Edge>,
  result: result::Result<Pipeline, Vec<PipelineError>>,
}

struct PipelineDriver {
  tried: Option<TriedPipeline>,
}

impl PipelineDriver {
  // init の前の状態を Default で作らず、モデルの「まだ作っていない」に合わせる。
  const fn untried() -> Self {
    Self { tried: None }
  }
}

fn model_node(node: &Node) -> Result<ModelNode> {
  let shape = match node.shape() {
    | Shape::Mdiamond => ModelShape::Mdiamond,
    | Shape::Msquare => ModelShape::Msquare,
    | Shape::Box => ModelShape::Box,
    | other => anyhow::bail!("the model has no shape {other}"),
  };
  Ok(ModelNode { id: node.id().to_string(), shape })
}

fn model_nodes(nodes: &[Node]) -> Result<OneLine<ModelNode>> {
  Ok(OneLine(nodes.iter().map(model_node).collect::<Result<_>>()?))
}

fn model_edge(edge: &Edge) -> ModelEdge {
  ModelEdge {
    from: edge.from().to_string(),
    to: edge.to().to_string(),
    label: edge.label().map(ToString::to_string).unwrap_or_default(),
  }
}

fn model_edges(edges: &[Edge]) -> OneLine<ModelEdge> {
  OneLine(edges.iter().map(model_edge).collect())
}

fn model_ids(ids: &[NodeId]) -> Vec<String> {
  ids.iter().map(ToString::to_string).collect()
}

fn model_error(error: &PipelineError) -> ModelPipelineError {
  match error {
    | PipelineError::Graph(GraphError::DuplicateNode(id)) => {
      ModelPipelineError::Graph(ModelGraphError::DuplicateNode(id.to_string()))
    },
    | PipelineError::Graph(GraphError::MissingSource(edge)) => {
      ModelPipelineError::Graph(ModelGraphError::MissingSource(model_edge(edge)))
    },
    | PipelineError::Graph(GraphError::MissingTarget(edge)) => {
      ModelPipelineError::Graph(ModelGraphError::MissingTarget(model_edge(edge)))
    },
    | PipelineError::MissingStart => ModelPipelineError::MissingStart,
    | PipelineError::MultipleStarts(ids) => ModelPipelineError::MultipleStarts(model_ids(ids)),
    | PipelineError::MissingExit => ModelPipelineError::MissingExit,
    | PipelineError::MultipleExits(ids) => ModelPipelineError::MultipleExits(model_ids(ids)),
    | PipelineError::UnreachableNode(id) => ModelPipelineError::UnreachableNode(id.to_string()),
    | PipelineError::StartHasIncoming(edge) => ModelPipelineError::StartHasIncoming(model_edge(edge)),
    | PipelineError::ExitHasOutgoing(edge) => ModelPipelineError::ExitHasOutgoing(model_edge(edge)),
  }
}

impl State<PipelineDriver> for PipelineState {
  fn from_driver(driver: &PipelineDriver) -> Result<Self> {
    let mut state = Self {
      pipeline_tried: driver.tried.is_some(),
      given_nodes: OneLine(Vec::new()),
      given_edges: OneLine(Vec::new()),
      pipeline_outcome: ModelOutcome::Untried,
      pipeline_nodes: OneLine(Vec::new()),
      pipeline_edges: OneLine(Vec::new()),
      pipeline_start: String::new(),
      pipeline_exit: String::new(),
      pipeline_errors: OneLine(Vec::new()),
    };
    if let Some(tried) = &driver.tried {
      state.given_nodes = model_nodes(&tried.given_nodes)?;
      state.given_edges = model_edges(&tried.given_edges);
      match &tried.result {
        | Ok(pipeline) => {
          state.pipeline_outcome = ModelOutcome::Built;
          state.pipeline_nodes = model_nodes(pipeline.graph().nodes())?;
          state.pipeline_edges = model_edges(pipeline.graph().edges());
          state.pipeline_start = pipeline.start().id().to_string();
          state.pipeline_exit = pipeline.exit().id().to_string();
        },
        | Err(errors) => {
          state.pipeline_outcome = ModelOutcome::Rejected;
          state.pipeline_errors = OneLine(errors.iter().map(model_error).collect());
        },
      }
    }
    Ok(state)
  }
}

fn node_id(text: &str) -> Result<NodeId> {
  NodeId::parse(text)
    .map_err(|error| anyhow::anyhow!("driver parse failed: action=createPipeline {text:?} -> {error:?}"))
}

/// The `type` of the node at each position. The rules read only the shape and the identifier, so the driver gives some
/// positions the handler type of another role.
const POSITION_HANDLERS: [Option<&str>; 4] = [None, Some("exit"), Some("custom.handler"), Some("start")];

fn pipeline_nodes(given: &[ModelNode]) -> Result<Vec<Node>> {
  given
    .iter()
    .zip(POSITION_HANDLERS)
    .map(|(node, handler)| {
      let shape = match node.shape {
        | ModelShape::Mdiamond => Some(Shape::Mdiamond),
        | ModelShape::Msquare => Some(Shape::Msquare),
        // 形を書かない node は box になる。モデルの Box はどちらも表す。
        | ModelShape::Box => None,
      };
      let handler = handler
        .map(|text| HandlerType::parse(text).map_err(|error| anyhow::anyhow!("handler type {text:?} -> {error:?}")))
        .transpose()?;
      Ok(Node::new(node_id(&node.id)?, None, shape, handler))
    })
    .collect()
}

fn pipeline_edges(given: &[ModelEdge]) -> Result<Vec<Edge>> {
  given.iter().map(|edge| Ok(Edge::new(node_id(&edge.from)?, node_id(&edge.to)?, None))).collect()
}

fn try_pipeline(given_nodes: Vec<Node>, given_edges: Vec<Edge>) -> Result<TriedPipeline> {
  let result = Pipeline::new(given_nodes.clone(), given_edges.clone());
  if let Ok(pipeline) = &result {
    let graph = pipeline.graph();
    anyhow::ensure!(graph.nodes() == given_nodes, "Pipeline::new changed the nodes: {given_nodes:?} -> {graph:?}");
    anyhow::ensure!(graph.edges() == given_edges, "Pipeline::new changed the edges: {given_edges:?} -> {graph:?}");
  }
  Ok(TriedPipeline { given_nodes, given_edges, result })
}

/// The first `count` items, as the model's `slice(0, count)` takes them.
fn first<T, const N: usize>(items: [T; N], count: i64) -> Result<Vec<T>> {
  Ok(items.into_iter().take(usize::try_from(count)?).collect())
}

impl Driver for PipelineDriver {
  type State = PipelineState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::untried(),
      // [utest->req~attractor-lint-rule-start-node~1]
      // [utest->req~attractor-lint-rule-terminal-node~1]
      // [utest->req~attractor-lint-rule-reachability~1]
      // [utest->req~attractor-lint-rule-edge-target-exists~1]
      // [utest->req~attractor-lint-rule-start-no-incoming~1]
      // [utest->req~attractor-lint-rule-exit-no-outgoing~1]
      // [utest->req~attractor-handler-exit-node-by-id~1]
      createPipeline(
        node_count: i64,
        id1: String,
        id2: String,
        id3: String,
        id4: String,
        shape1: ModelShape,
        shape2: ModelShape,
        shape3: ModelShape,
        shape4: ModelShape,
        edge_count: i64,
        edge1: ModelEdge,
        edge2: ModelEdge,
        edge3: ModelEdge
      ) => {
        let nodes = [
          ModelNode { id: id1, shape: shape1 },
          ModelNode { id: id2, shape: shape2 },
          ModelNode { id: id3, shape: shape3 },
          ModelNode { id: id4, shape: shape4 },
        ];
        let nodes = pipeline_nodes(&first(nodes, node_count)?)?;
        let edges = pipeline_edges(&first([edge1, edge2, edge3], edge_count)?)?;
        self.tried = Some(try_pipeline(nodes, edges)?);
      },
    })
  }
}

#[quint_run(spec = "../../models/attractor/pipeline.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn pipeline_matches_model() -> impl Driver {
  PipelineDriver::untried()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/attractor/pipeline.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn pipeline_matches_model_with_random_seed() -> impl Driver {
  PipelineDriver::untried()
}
