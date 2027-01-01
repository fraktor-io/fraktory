//! Examples and properties of `Node`, `Edge`, and `Graph`.
//!
//! They cover what the reference model `models/attractor/graph.qnt` leaves out: the shape and handler of the nodes in a
//! graph, more nodes, edges, and ids than the model has, and the rules of the label texts.

use fraktory_domain::attractor::handler::{BuiltInHandlerType, HandlerType};
use fraktory_domain::attractor::label::{EdgeLabel, NodeLabel, ParseEdgeLabelError, ParseNodeLabelError};
use fraktory_domain::attractor::{Edge, Graph, GraphError, Node, NodeId, Shape};
use proptest::{option, prelude::*, sample::select};

const SHAPES: [Shape; 9] = [
  Shape::Mdiamond,
  Shape::Msquare,
  Shape::Box,
  Shape::Hexagon,
  Shape::Diamond,
  Shape::Component,
  Shape::Tripleoctagon,
  Shape::Parallelogram,
  Shape::House,
];

fn id(text: &str) -> NodeId {
  NodeId::parse(text).unwrap()
}

fn node(text: &str) -> Node {
  Node::new(id(text), None, None, None)
}

fn nodes(ids: &[&str]) -> Vec<Node> {
  ids.iter().copied().map(node).collect()
}

fn edge(from: &str, to: &str) -> Edge {
  Edge::new(id(from), id(to), None)
}

fn duplicate(text: &str) -> GraphError {
  GraphError::DuplicateNode(id(text))
}

#[test]
fn a_node_without_attributes_is_a_box_shown_by_its_id() {
  let plain = node("plan");
  assert_eq!(plain.id(), &id("plan"));
  assert_eq!(plain.label(), None);
  assert_eq!(plain.display_name(), "plan");
  assert_eq!(plain.shape(), Shape::Box);
  assert_eq!(plain.handler(), &HandlerType::BuiltIn(BuiltInHandlerType::Codergen));
}

#[test]
fn a_written_type_overrides_the_handler_of_the_shape() {
  let custom = HandlerType::parse("custom.handler").unwrap();
  let labeled = Node::new(id("x"), Some(NodeLabel::parse("Ask").unwrap()), Some(Shape::Hexagon), Some(custom.clone()));
  assert_eq!(labeled.display_name(), "Ask");
  assert_eq!(labeled.shape(), Shape::Hexagon);
  assert_eq!(labeled.handler(), &custom);
}

#[test]
fn labels_reject_only_the_empty_text() {
  assert_eq!(NodeLabel::parse(""), Err(ParseNodeLabelError::Empty));
  assert_eq!(EdgeLabel::parse(""), Err(ParseEdgeLabelError::Empty));
  assert_eq!(NodeLabel::parse(" ").unwrap().as_str(), " ");
  assert_eq!(EdgeLabel::parse(" ").unwrap().as_str(), " ");
}

#[test]
fn a_graph_may_be_empty() {
  let graph = Graph::new(Vec::new(), Vec::new()).unwrap();
  assert!(graph.nodes().is_empty());
  assert!(graph.edges().is_empty());
}

#[test]
fn parallel_edges_self_loops_and_cycles_are_accepted() {
  let edges = vec![edge("a", "b"), edge("b", "c"), edge("c", "a"), edge("a", "b"), edge("b", "b")];
  let graph = Graph::new(nodes(&["a", "b", "c"]), edges.clone()).unwrap();
  assert_eq!(graph.edges(), edges);
}

#[test]
fn duplicates_are_reported_in_the_order_of_their_second_nodes() {
  assert_eq!(Graph::new(nodes(&["a", "b", "b", "a"]), Vec::new()), Err(vec![duplicate("b"), duplicate("a")]));
}

#[test]
fn an_id_written_many_times_is_reported_once() {
  assert_eq!(Graph::new(nodes(&["a", "a", "a", "a"]), Vec::new()), Err(vec![duplicate("a")]));
}

#[test]
fn a_missing_end_of_the_third_edge_is_reported() {
  let edges = vec![edge("a", "b"), edge("b", "c"), edge("c", "d")];
  assert_eq!(Graph::new(nodes(&["a", "b", "c"]), edges), Err(vec![GraphError::MissingTarget(edge("c", "d"))]));
}

#[test]
fn parallel_edges_with_missing_ends_are_reported_once_per_edge() {
  assert_eq!(
    Graph::new(Vec::new(), vec![edge("x", "y"), edge("x", "y")]),
    Err(vec![
      GraphError::MissingSource(edge("x", "y")),
      GraphError::MissingTarget(edge("x", "y")),
      GraphError::MissingSource(edge("x", "y")),
      GraphError::MissingTarget(edge("x", "y")),
    ])
  );
}

#[test]
fn duplicates_come_before_missing_ends_in_the_order_of_the_edges() {
  assert_eq!(
    Graph::new(nodes(&["a", "a"]), vec![edge("a", "x"), edge("y", "a"), edge("z", "z")]),
    Err(vec![
      duplicate("a"),
      GraphError::MissingTarget(edge("a", "x")),
      GraphError::MissingSource(edge("y", "a")),
      GraphError::MissingSource(edge("z", "z")),
      GraphError::MissingTarget(edge("z", "z")),
    ])
  );
}

/// The first `count` ids of a small set, so that random lists repeat ids and miss ends often.
fn any_id(count: usize) -> impl Strategy<Value = NodeId> {
  (0..count).prop_map(|index| id(&format!("n{index}")))
}

fn any_label() -> impl Strategy<Value = Option<String>> {
  option::of("\\PC{1,4}")
}

fn any_handler() -> impl Strategy<Value = Option<HandlerType>> {
  option::of(select(vec!["start", "tool", "codergen", "custom.handler", "x"]))
    .prop_map(|name| name.map(|text| HandlerType::parse(text).unwrap()))
}

fn any_shape() -> impl Strategy<Value = Option<Shape>> {
  option::of(select(SHAPES.to_vec()))
}

fn any_node(ids: usize) -> impl Strategy<Value = Node> {
  (any_id(ids), any_label(), any_shape(), any_handler()).prop_map(|(id, label, shape, handler)| {
    Node::new(id, label.map(|text| NodeLabel::parse(&text).unwrap()), shape, handler)
  })
}

fn any_edge(ids: usize) -> impl Strategy<Value = Edge> {
  (any_id(ids), any_id(ids), any_label())
    .prop_map(|(from, to, label)| Edge::new(from, to, label.map(|text| EdgeLabel::parse(&text).unwrap())))
}

/// The errors by the definition of the design: an id at its second node, then the missing ends of each edge.
fn expected_errors(nodes: &[Node], edges: &[Edge]) -> Vec<GraphError> {
  let count = |id: &NodeId, until: usize| nodes[..until].iter().filter(|node| node.id() == id).count();
  let mut errors = Vec::new();
  for (index, node) in nodes.iter().enumerate() {
    if count(node.id(), index + 1) == 2 {
      errors.push(GraphError::DuplicateNode(node.id().clone()));
    }
  }
  for edge in edges {
    if count(edge.from(), nodes.len()) == 0 {
      errors.push(GraphError::MissingSource(edge.clone()));
    }
    if count(edge.to(), nodes.len()) == 0 {
      errors.push(GraphError::MissingTarget(edge.clone()));
    }
  }
  errors
}

proptest! {
  #[test]
  fn a_node_keeps_what_was_written_and_fills_in_the_rest(
    id in any_id(4), label in any_label(), shape in any_shape(), handler in any_handler(),
  ) {
    let node_label = label.as_deref().map(|text| NodeLabel::parse(text).unwrap());
    let node = Node::new(id.clone(), node_label.clone(), shape, handler.clone());
    let expected_shape = shape.unwrap_or(Shape::Box);
    prop_assert_eq!(node.id(), &id);
    prop_assert_eq!(node.label(), node_label.as_ref());
    prop_assert_eq!(node.display_name(), label.unwrap_or_else(|| id.to_string()));
    prop_assert_eq!(node.shape(), expected_shape);
    prop_assert_eq!(node.handler(), &handler.unwrap_or(HandlerType::BuiltIn(expected_shape.handler_type())));
  }

  #[test]
  fn labels_keep_any_text_that_is_not_empty(text in "(?s).{1,16}") {
    prop_assert_eq!(NodeLabel::parse(&text).unwrap().to_string(), text.as_str());
    prop_assert_eq!(EdgeLabel::parse(&text).unwrap().to_string(), text.as_str());
  }

  #[test]
  fn a_graph_keeps_valid_lists_and_rejects_others_with_every_reason(
    nodes in proptest::collection::vec(any_node(6), 0..8),
    edges in proptest::collection::vec(any_edge(6), 0..8),
  ) {
    let errors = expected_errors(&nodes, &edges);
    match Graph::new(nodes.clone(), edges.clone()) {
      | Ok(graph) => {
        prop_assert!(errors.is_empty(), "accepted despite {:?}", errors);
        prop_assert_eq!(graph.nodes(), nodes);
        prop_assert_eq!(graph.edges(), edges);
      },
      | Err(actual) => {
        prop_assert!(!actual.is_empty());
        prop_assert_eq!(actual, errors);
      },
    }
  }

  // ランダムな並びは id が重なりやすいので、重ならない node と、端のある辺だけの並びも作る。
  #[test]
  fn a_graph_with_distinct_nodes_and_existing_ends_is_built(
    attributes in proptest::collection::vec((any_label(), any_shape(), any_handler()), 1..8),
    ends in proptest::collection::vec((any::<prop::sample::Index>(), any::<prop::sample::Index>()), 0..12),
  ) {
    let nodes: Vec<Node> = attributes
      .into_iter()
      .enumerate()
      .map(|(index, (label, shape, handler))| {
        Node::new(id(&format!("n{index}")), label.map(|text| NodeLabel::parse(&text).unwrap()), shape, handler)
      })
      .collect();
    let edges: Vec<Edge> = ends
      .into_iter()
      .map(|(from, to)| Edge::new(from.get(&nodes).id().clone(), to.get(&nodes).id().clone(), None))
      .collect();
    let graph = Graph::new(nodes.clone(), edges.clone()).unwrap();
    prop_assert_eq!(graph.nodes(), nodes);
    prop_assert_eq!(graph.edges(), edges);
  }
}
