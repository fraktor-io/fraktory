//! Examples and properties of `Pipeline` and `PipelineError`.
//!
//! They cover what the reference model `models/attractor/pipeline.qnt` leaves out: pipelines with a cycle through two
//! nodes, more nodes and edges than the model has, every shape, the handler types, and the texts of the errors.

use fraktory_domain::attractor::handler::HandlerType;
use fraktory_domain::attractor::label::EdgeLabel;
use fraktory_domain::attractor::{Edge, Graph, GraphError, Node, NodeId, Pipeline, PipelineError, Shape};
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

fn ids(texts: &[&str]) -> Vec<NodeId> {
  texts.iter().copied().map(id).collect()
}

fn node(text: &str) -> Node {
  Node::new(id(text), None, None, None)
}

fn shaped(text: &str, shape: Shape) -> Node {
  Node::new(id(text), None, Some(shape), None)
}

fn edge(from: &str, to: &str) -> Edge {
  Edge::new(id(from), id(to), None)
}

/// The identifiers of the start and exit nodes of the pipeline, or the errors.
fn ends(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<(String, String), Vec<PipelineError>> {
  Pipeline::new(nodes, edges).map(|pipeline| (pipeline.start().id().to_string(), pipeline.exit().id().to_string()))
}

fn built(start: &str, exit: &str) -> Result<(String, String), Vec<PipelineError>> {
  Ok((start.to_owned(), exit.to_owned()))
}

// [utest->req~attractor-lint-rule-start-node~1]
// [utest->req~attractor-lint-rule-terminal-node~1]
#[test]
fn shapes_alone_decide_the_start_and_the_exit() {
  let nodes = vec![shaped("begin", Shape::Mdiamond), shaped("done", Shape::Msquare)];
  assert_eq!(ends(nodes, vec![edge("begin", "done")]), built("begin", "done"));
}

// [utest->req~attractor-lint-rule-start-node~1]
// [utest->req~attractor-lint-rule-terminal-node~1]
// [utest->req~attractor-handler-exit-node-by-id~1]
#[test]
fn identifiers_alone_decide_the_start_and_the_exit() {
  for start in ["start", "Start"] {
    for exit in ["exit", "end"] {
      assert_eq!(ends(vec![node(exit), node(start)], vec![edge(start, exit)]), built(start, exit));
    }
  }
}

#[test]
fn a_node_that_matches_by_shape_and_by_identifier_counts_once() {
  let nodes = vec![shaped("start", Shape::Mdiamond), shaped("exit", Shape::Msquare)];
  assert_eq!(ends(nodes, vec![edge("start", "exit")]), built("start", "exit"));
}

// [utest->req~attractor-lint-rule-terminal-node~1]
#[test]
fn a_match_by_shape_and_another_match_by_identifier_are_two_exits() {
  let nodes = vec![shaped("start", Shape::Mdiamond), shaped("done", Shape::Msquare), node("exit")];
  let edges = vec![edge("start", "done"), edge("start", "exit")];
  assert_eq!(ends(nodes, edges), Err(vec![PipelineError::MultipleExits(ids(&["done", "exit"]))]));
}

// [utest->req~attractor-lint-rule-start-node~1]
#[test]
fn a_match_by_shape_and_another_match_by_identifier_are_two_starts() {
  let nodes = vec![shaped("begin", Shape::Mdiamond), node("start"), node("exit")];
  assert_eq!(
    ends(nodes, vec![edge("begin", "exit"), edge("start", "exit")]),
    Err(vec![PipelineError::MultipleStarts(ids(&["begin", "start"]))])
  );
}

#[test]
fn an_identifier_counts_even_when_the_shape_says_something_else() {
  let nodes = vec![shaped("begin", Shape::Mdiamond), shaped("start", Shape::Msquare)];
  assert_eq!(
    ends(nodes, vec![edge("begin", "start")]),
    Err(vec![PipelineError::MultipleStarts(ids(&["begin", "start"]))])
  );
}

#[test]
fn two_matches_of_the_same_kind_are_too_many() {
  assert_eq!(
    ends(vec![shaped("a", Shape::Mdiamond), shaped("b", Shape::Mdiamond), node("exit")], Vec::new()),
    Err(vec![PipelineError::MultipleStarts(ids(&["a", "b"]))])
  );
  assert_eq!(
    ends(vec![node("start"), node("Start"), node("exit"), node("end")], Vec::new()),
    Err(vec![
      PipelineError::MultipleStarts(ids(&["start", "Start"])),
      PipelineError::MultipleExits(ids(&["exit", "end"])),
    ])
  );
}

// [utest->req~attractor-lint-rule-start-node~1]
// [utest->req~attractor-lint-rule-terminal-node~1]
// [utest->req~attractor-handler-exit-node-by-id~1]
#[test]
fn other_spellings_mark_neither_the_start_nor_the_exit() {
  for (start, exit) in [("START", "EXIT"), ("start_1", "exit_1"), ("begin", "End"), ("star", "Exit"), ("a", "END")] {
    assert_eq!(
      ends(vec![node(start), node(exit)], vec![edge(start, exit)]),
      Err(vec![PipelineError::MissingStart, PipelineError::MissingExit]),
      "{start} {exit}"
    );
  }
  assert_eq!(
    ends(vec![node("start"), node("Exit")], vec![edge("start", "Exit")]),
    Err(vec![PipelineError::MissingExit])
  );
}

// [utest->req~attractor-lint-rule-start-node~1]
// [utest->req~attractor-lint-rule-terminal-node~1]
#[test]
fn no_nodes_have_no_start_and_no_exit() {
  assert_eq!(ends(Vec::new(), Vec::new()), Err(vec![PipelineError::MissingStart, PipelineError::MissingExit]));
}

#[test]
fn one_node_may_be_both_the_start_and_the_exit() {
  assert_eq!(ends(vec![shaped("start", Shape::Msquare)], Vec::new()), built("start", "start"));
  assert_eq!(
    ends(vec![shaped("start", Shape::Msquare)], vec![edge("start", "start")]),
    Err(vec![
      PipelineError::StartHasIncoming(edge("start", "start")),
      PipelineError::ExitHasOutgoing(edge("start", "start")),
    ])
  );
}

#[test]
fn a_repeated_start_is_a_duplicate_and_two_starts() {
  assert_eq!(
    ends(vec![node("start"), node("start"), node("exit")], vec![edge("start", "exit")]),
    Err(vec![
      PipelineError::Graph(GraphError::DuplicateNode(id("start"))),
      PipelineError::MultipleStarts(ids(&["start", "start"])),
    ])
  );
}

#[test]
fn a_repeated_exit_is_a_duplicate_and_two_exits() {
  assert_eq!(
    ends(vec![node("start"), node("exit"), node("exit")], vec![edge("start", "exit")]),
    Err(vec![
      PipelineError::Graph(GraphError::DuplicateNode(id("exit"))),
      PipelineError::MultipleExits(ids(&["exit", "exit"])),
    ])
  );
}

// [utest->req~attractor-lint-rule-edge-target-exists~1]
#[test]
fn a_missing_target_is_reported_together_with_the_missing_start_and_exit() {
  assert_eq!(
    ends(vec![node("a")], vec![edge("a", "b")]),
    Err(vec![
      PipelineError::Graph(GraphError::MissingTarget(edge("a", "b"))),
      PipelineError::MissingStart,
      PipelineError::MissingExit,
    ])
  );
}

#[test]
fn a_cycle_through_two_nodes_and_self_loops_may_lie_between_the_start_and_the_exit() {
  let edges = vec![edge("start", "a"), edge("a", "Exit"), edge("Exit", "a"), edge("Exit", "exit")];
  assert_eq!(ends(vec![node("start"), node("a"), node("Exit"), node("exit")], edges.clone()), built("start", "exit"));
  let with_loop = [edges, vec![edge("a", "a")]].concat();
  assert_eq!(ends(vec![node("exit"), node("Exit"), node("a"), node("start")], with_loop), built("start", "exit"));
}

// [utest->req~attractor-lint-rule-reachability~1]
#[test]
fn a_cycle_that_no_path_enters_is_unreachable() {
  let edges = vec![edge("start", "exit"), edge("a", "b"), edge("b", "a")];
  assert_eq!(
    ends(vec![node("start"), node("a"), node("b"), node("exit")], edges),
    Err(vec![PipelineError::UnreachableNode(id("a")), PipelineError::UnreachableNode(id("b"))])
  );
}

#[test]
fn edges_are_not_followed_backwards() {
  let edges = vec![edge("start", "exit"), edge("a", "exit")];
  assert_eq!(
    ends(vec![node("start"), node("a"), node("exit")], edges),
    Err(vec![PipelineError::UnreachableNode(id("a"))])
  );
}

#[test]
fn a_path_does_not_pass_through_an_identifier_without_a_node() {
  let edges = vec![edge("start", "exit"), edge("start", "ghost"), edge("ghost", "a")];
  assert_eq!(
    ends(vec![node("start"), node("a"), node("exit")], edges),
    Err(vec![
      PipelineError::Graph(GraphError::MissingTarget(edge("start", "ghost"))),
      PipelineError::Graph(GraphError::MissingSource(edge("ghost", "a"))),
      PipelineError::UnreachableNode(id("a")),
    ])
  );
}

// [utest->req~attractor-lint-rule-start-no-incoming~1]
// [utest->req~attractor-lint-rule-exit-no-outgoing~1]
#[test]
fn every_edge_into_the_start_and_out_of_the_exit_is_reported() {
  let looped = vec![edge("start", "a"), edge("a", "start"), edge("a", "exit"), edge("a", "start"), edge("exit", "a")];
  assert_eq!(
    ends(vec![node("start"), node("a"), node("exit")], looped),
    Err(vec![
      PipelineError::StartHasIncoming(edge("a", "start")),
      PipelineError::StartHasIncoming(edge("a", "start")),
      PipelineError::ExitHasOutgoing(edge("exit", "a")),
    ])
  );
}

#[test]
fn an_undecided_start_hides_only_the_rules_that_need_it() {
  let edges = vec![edge("a", "start"), edge("exit", "a")];
  assert_eq!(
    ends(vec![node("start"), node("Start"), node("a"), node("exit")], edges),
    Err(vec![
      PipelineError::MultipleStarts(ids(&["start", "Start"])),
      PipelineError::ExitHasOutgoing(edge("exit", "a")),
    ])
  );
}

#[test]
fn an_undecided_exit_hides_only_the_rule_that_needs_it() {
  let edges = vec![edge("exit", "start"), edge("end", "exit")];
  assert_eq!(
    ends(vec![node("start"), node("exit"), node("end")], edges),
    Err(vec![
      PipelineError::MultipleExits(ids(&["exit", "end"])),
      PipelineError::UnreachableNode(id("exit")),
      PipelineError::UnreachableNode(id("end")),
      PipelineError::StartHasIncoming(edge("exit", "start")),
    ])
  );
}

#[test]
fn the_reasons_of_all_rules_come_in_the_documented_order() {
  let nodes = vec![node("start"), node("a"), node("a"), node("exit")];
  let edges =
    vec![edge("exit", "exit"), edge("a", "start"), edge("start", "exit"), edge("start", "ghost"), edge("ghost", "a")];
  let errors = Pipeline::new(nodes, edges).unwrap_err();
  assert_eq!(
    errors,
    vec![
      PipelineError::Graph(GraphError::DuplicateNode(id("a"))),
      PipelineError::Graph(GraphError::MissingTarget(edge("start", "ghost"))),
      PipelineError::Graph(GraphError::MissingSource(edge("ghost", "a"))),
      PipelineError::UnreachableNode(id("a")),
      PipelineError::UnreachableNode(id("a")),
      PipelineError::StartHasIncoming(edge("a", "start")),
      PipelineError::ExitHasOutgoing(edge("exit", "exit")),
    ]
  );
}

#[test]
fn the_handler_type_does_not_decide_the_start_or_the_exit() {
  let tool = HandlerType::parse("tool").unwrap();
  let exit_type = HandlerType::parse("exit").unwrap();
  let begin = Node::new(id("begin"), None, Some(Shape::Mdiamond), Some(tool.clone()));
  let done = Node::new(id("done"), None, Some(Shape::Msquare), Some(tool));
  let middle = Node::new(id("middle"), None, None, Some(exit_type));
  let edges = vec![edge("begin", "middle"), edge("middle", "done")];
  assert_eq!(ends(vec![begin, middle, done], edges), built("begin", "done"));
}

#[test]
fn a_shape_of_another_kind_does_not_take_the_role_from_the_identifier() {
  let nodes = vec![shaped("start", Shape::Hexagon), shaped("end", Shape::Diamond)];
  assert_eq!(ends(nodes, vec![edge("start", "end")]), built("start", "end"));
}

/// One value of every variant, with its rule, its nodes, its edge, and its text.
#[test]
fn an_error_tells_its_rule_its_nodes_its_edge_and_how_to_correct_it() {
  let start_match = "A node matches by shape Mdiamond or by identifier start or Start.";
  let exit_match = "A node matches by shape Msquare or by identifier exit or end.";
  let cases = [
    (
      PipelineError::Graph(GraphError::DuplicateNode(id("a"))),
      ("duplicate_node", ids(&["a"]), None),
      "two or more nodes have the identifier a. Give each node its own identifier.".to_owned(),
    ),
    (
      PipelineError::Graph(GraphError::MissingSource(edge("x", "y"))),
      ("edge_source_exists", Vec::new(), Some(edge("x", "y"))),
      "the edge x -> y leaves x, but no node has this identifier. Add the node or correct the edge.".to_owned(),
    ),
    (
      PipelineError::Graph(GraphError::MissingTarget(edge("x", "y"))),
      ("edge_target_exists", Vec::new(), Some(edge("x", "y"))),
      "the edge x -> y enters y, but no node has this identifier. Add the node or correct the edge.".to_owned(),
    ),
    (
      PipelineError::MissingStart,
      ("start_node", Vec::new(), None),
      format!("exactly one start node is required, but no node matches. {start_match} Add a start node."),
    ),
    (
      PipelineError::MultipleStarts(ids(&["begin", "start"])),
      ("start_node", ids(&["begin", "start"]), None),
      format!(
        "exactly one start node is required, but 2 nodes match: begin, start. {start_match} \
         Rename or change the shape of the nodes that are not the start node."
      ),
    ),
    (
      PipelineError::MissingExit,
      ("terminal_node", Vec::new(), None),
      format!("exactly one exit node is required, but no node matches. {exit_match} Add an exit node."),
    ),
    (
      PipelineError::MultipleExits(ids(&["done", "exit", "end"])),
      ("terminal_node", ids(&["done", "exit", "end"]), None),
      format!(
        "exactly one exit node is required, but 3 nodes match: done, exit, end. {exit_match} \
         Rename or change the shape of the nodes that are not the exit node."
      ),
    ),
    (
      PipelineError::UnreachableNode(id("a")),
      ("reachability", ids(&["a"]), None),
      "no path leads from the start node to the node a. Add an edge that leads to it or remove the node.".to_owned(),
    ),
    (
      PipelineError::StartHasIncoming(edge("a", "start")),
      ("start_no_incoming", Vec::new(), Some(edge("a", "start"))),
      "the edge a -> start enters the start node. Remove the edge or change its target.".to_owned(),
    ),
    (
      PipelineError::ExitHasOutgoing(edge("exit", "a")),
      ("exit_no_outgoing", Vec::new(), Some(edge("exit", "a"))),
      "the edge exit -> a leaves the exit node. Remove the edge or change its source.".to_owned(),
    ),
  ];
  for (error, (rule, nodes, edge), text) in cases {
    assert_eq!(error.rule(), rule);
    assert_eq!(error.nodes(), nodes, "{rule}");
    assert_eq!(error.edge(), edge.as_ref(), "{rule}");
    assert_eq!(error.to_string(), text);
  }
}

/// The identifiers of the start and exit nodes and of ordinary nodes, so that random lists hit every rule.
fn any_id() -> impl Strategy<Value = NodeId> {
  select(vec!["start", "Start", "exit", "end", "Exit", "a", "b", "c", "d"]).prop_map(id)
}

fn any_shape() -> impl Strategy<Value = Option<Shape>> {
  // 形が偏ると候補が多くなりすぎるので、形を書かない node を多めにする。
  option::weighted(0.3, select(SHAPES.to_vec()))
}

fn any_handler() -> impl Strategy<Value = Option<HandlerType>> {
  option::of(select(vec!["start", "exit", "tool", "custom.handler"]))
    .prop_map(|name| name.map(|text| HandlerType::parse(text).unwrap()))
}

fn any_node() -> impl Strategy<Value = Node> {
  (any_id(), any_shape(), any_handler()).prop_map(|(id, shape, handler)| Node::new(id, None, shape, handler))
}

fn any_edge() -> impl Strategy<Value = Edge> {
  (any_id(), any_id(), option::of(Just("next")))
    .prop_map(|(from, to, label)| Edge::new(from, to, label.map(|text| EdgeLabel::parse(text).unwrap())))
}

/// Which positions a path leads to, from each position, by the Floyd-Warshall algorithm.
fn paths(nodes: &[Node], edges: &[Edge]) -> Vec<Vec<bool>> {
  let count = nodes.len();
  let mut leads: Vec<Vec<bool>> = (0..count)
    .map(|from| {
      (0..count)
        .map(|to| {
          nodes[from].id() == nodes[to].id()
            || edges.iter().any(|edge| edge.from() == nodes[from].id() && edge.to() == nodes[to].id())
        })
        .collect()
    })
    .collect();
  for middle in 0..count {
    for from in 0..count {
      for to in 0..count {
        leads[from][to] |= leads[from][middle] && leads[middle][to];
      }
    }
  }
  leads
}

/// The positions of the nodes with the shape or with one of the identifiers.
fn matches(nodes: &[Node], shape: Shape, names: [&str; 2]) -> Vec<usize> {
  nodes
    .iter()
    .enumerate()
    .filter(|(_, node)| node.shape() == shape || names.contains(&node.id().as_str()))
    .map(|(index, _)| index)
    .collect()
}

/// The errors after those of `Graph::new`, by the table of the design.
fn expected_errors(nodes: &[Node], edges: &[Edge]) -> Vec<PipelineError> {
  let starts = matches(nodes, Shape::Mdiamond, ["start", "Start"]);
  let exits = matches(nodes, Shape::Msquare, ["exit", "end"]);
  let ids_at = |positions: &[usize]| positions.iter().map(|&index| nodes[index].id().clone()).collect::<Vec<_>>();
  let mut errors = Vec::new();
  match starts.len() {
    | 0 => errors.push(PipelineError::MissingStart),
    | 1 => {},
    | _ => errors.push(PipelineError::MultipleStarts(ids_at(&starts))),
  }
  match exits.len() {
    | 0 => errors.push(PipelineError::MissingExit),
    | 1 => {},
    | _ => errors.push(PipelineError::MultipleExits(ids_at(&exits))),
  }
  if let [start] = starts[..] {
    let leads = &paths(nodes, edges)[start];
    let unreachable = nodes.iter().zip(leads).filter(|(_, &reached)| !reached);
    errors.extend(unreachable.map(|(node, _)| PipelineError::UnreachableNode(node.id().clone())));
    let incoming = edges.iter().filter(|edge| edge.to() == nodes[start].id());
    errors.extend(incoming.cloned().map(PipelineError::StartHasIncoming));
  }
  if let [exit] = exits[..] {
    let outgoing = edges.iter().filter(|edge| edge.from() == nodes[exit].id());
    errors.extend(outgoing.cloned().map(PipelineError::ExitHasOutgoing));
  }
  errors
}

proptest! {
  // [utest->req~attractor-lint-rule-start-node~1]
  // [utest->req~attractor-lint-rule-terminal-node~1]
  // [utest->req~attractor-lint-rule-reachability~1]
  // [utest->req~attractor-lint-rule-edge-target-exists~1]
  // [utest->req~attractor-lint-rule-start-no-incoming~1]
  // [utest->req~attractor-lint-rule-exit-no-outgoing~1]
  #[test]
  fn random_lists_get_every_reason_in_order(
    nodes in proptest::collection::vec(any_node(), 0..9),
    edges in proptest::collection::vec(any_edge(), 0..14),
  ) {
    let mut errors: Vec<PipelineError> = match Graph::new(nodes.clone(), edges.clone()) {
      | Ok(_) => Vec::new(),
      | Err(reasons) => reasons.into_iter().map(PipelineError::Graph).collect(),
    };
    errors.extend(expected_errors(&nodes, &edges));
    match Pipeline::new(nodes.clone(), edges.clone()) {
      | Ok(pipeline) => {
        prop_assert!(errors.is_empty(), "accepted despite {:?}", errors);
        prop_assert_eq!(pipeline.graph().nodes(), nodes);
        prop_assert_eq!(pipeline.graph().edges(), edges);
      },
      | Err(actual) => prop_assert_eq!(actual, errors),
    }
  }

  // ランダムな並びからは Pipeline がほとんど作れないので、作れる形から始める。
  // 開始から順に、前にある node から1本ずつ辺を引くと、全部の node に着ける。そこへ閉路と自己辺になる辺を足す。
  #[test]
  fn a_large_graph_with_cycles_and_self_loops_is_built(
    parents in proptest::collection::vec(any::<prop::sample::Index>(), 1..24),
    extra in proptest::collection::vec((any::<prop::sample::Index>(), any::<prop::sample::Index>()), 0..60),
    exit_parent in any::<prop::sample::Index>(),
    rotation in any::<prop::sample::Index>(),
  ) {
    let names: Vec<String> = (1..=parents.len()).map(|index| format!("n{index}")).collect();
    let mut edges = Vec::new();
    for (index, parent) in parents.iter().enumerate() {
      let from = parent.index(index + 1);
      edges.push(edge(if from == 0 { "start" } else { &names[from - 1] }, &names[index]));
    }
    edges.extend(extra.iter().map(|(from, to)| edge(from.get(&names), to.get(&names))));
    edges.push(edge(exit_parent.get(&names), "exit"));
    let mut nodes: Vec<Node> = names.iter().map(|name| node(name)).chain([node("start"), node("exit")]).collect();
    nodes.rotate_left(rotation.index(names.len() + 2));
    let pipeline = Pipeline::new(nodes.clone(), edges.clone()).unwrap();
    prop_assert_eq!(pipeline.start().id(), &id("start"));
    prop_assert_eq!(pipeline.exit().id(), &id("exit"));
    prop_assert_eq!(pipeline.graph().nodes(), nodes);
    prop_assert_eq!(pipeline.graph().edges(), edges);
  }
}
