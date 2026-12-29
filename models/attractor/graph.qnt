// Graph、Node、Edge の参照モデル。設計は docs/design/attractor-graph.md にある。
// - Node::new が、書かれていない label、shape、type に既定値を入れる規則（仕様 §2.6）
// - Graph::new が、node の並びと辺の並びから Graph を作るか、理由を全部返す規則
// 検査は1手で足りる。createNode は Node の側の変数だけを、createGraph は Graph の側の変数だけを新しく決め、その値は
// その手の入力だけで決まる（もう一方の側は前の値を写す）。どの不変条件も、片方の側の変数だけを見る。両方の側を見る
// 不変条件を足すときは、手数を見直す。
module graph {
  import types.* from "./types"
  import value_rules.shapeName from "./value_rules"
  import value_rules.resolveNodeHandlerName from "./value_rules"

  // label の "" は、label がないことを表す。
  type Edge = { from: NodeId, to: NodeId, label: str }
  // 辺の検査は node の id しか読まない。label は、同じ id の node を取り違えたり上書きしたりしたときに見分けるために持つ。
  type Node = { id: NodeId, label: str }
  type GraphError = DuplicateNode(NodeId) | MissingSource(Edge) | MissingTarget(Edge)
  // Untried は、まだ Graph を作っていないことを表すテスト用の値で、ドメインの値ではない。
  type Outcome = Untried | Built | Rejected

  pure val IDS: Set[NodeId] = Set("a", "b", "c")
  // "" は、属性が書かれていないことを表す。
  pure val LABEL_TEXTS: Set[str] = Set("", "Plan")
  pure val SHAPE_SAMPLES: str -> Shape = Map(
    "Mdiamond" -> Mdiamond,
    "Msquare" -> Msquare,
    "hexagon" -> Hexagon,
  )
  pure val TYPE_TEXTS: Set[str] = Set("", "tool", "custom.handler")
  pure val EDGES: Set[Edge] = tuples(IDS, IDS, LABEL_TEXTS).map(((source, target, label)) => { from: source, to: target, label: label })

  pure def displayNameOf(id: NodeId, label_text: str): str = if (label_text == "") id else label_text

  pure def shapeOf(shape_text: str): Shape = if (shape_text == "") Box else SHAPE_SAMPLES.get(shape_text)

  pure def occurrences(nodes: List[Node], id: NodeId): int =
    nodes.foldl(0, (count, node) => if (node.id == id) count + 1 else count)

  pure def declares(nodes: List[Node], id: NodeId): bool = occurrences(nodes, id) > 0

  // 同じ id の2つ目の node で1回だけ報告する。
  pure def duplicateErrors(nodes: List[Node]): List[GraphError] =
    nodes.foldl({ seen: [], errors: [] }, (acc, node) => {
      seen: acc.seen.append(node),
      errors: if (occurrences(acc.seen, node.id) == 1) acc.errors.append(DuplicateNode(node.id)) else acc.errors,
    }).errors

  pure def sourceErrors(nodes: List[Node], edge: Edge): List[GraphError] =
    if (declares(nodes, edge.from)) [] else [MissingSource(edge)]

  pure def targetErrors(nodes: List[Node], edge: Edge): List[GraphError] =
    if (declares(nodes, edge.to)) [] else [MissingTarget(edge)]

  // node の重なりを先に、次に辺を書かれた順に、1本の辺の中では出どころ、行き先の順に並べる。
  pure def graphErrors(nodes: List[Node], edges: List[Edge]): List[GraphError] =
    edges.foldl(duplicateErrors(nodes), (errors, edge) =>
      errors.concat(sourceErrors(nodes, edge)).concat(targetErrors(nodes, edge)))

  // 直前に作った Node。まだ作っていないときは、どれも ""。node_label は、label がないときも ""。
  // given_shape と given_type は Node::new に渡した属性で、書かれていないときは ""。
  var given_shape: str
  var given_type: str
  var node_id: str
  var node_label: str
  var node_display_name: str
  var node_shape: str
  var node_handler: str
  // Graph::new を呼んだことがあるか。結果の outcome とは別に記録する。
  var graph_tried: bool
  // 直前に Graph::new に渡した並び。
  var given_nodes: List[Node]
  var given_edges: List[Edge]
  // 直前の Graph::new の結果。Graph は Built のときだけあり、ほかでは空の並びにする。
  var outcome: Outcome
  var graph_nodes: List[Node]
  var graph_edges: List[Edge]
  var graph_errors: List[GraphError]

  action init = all {
    given_shape' = "",
    given_type' = "",
    node_id' = "",
    node_label' = "",
    node_display_name' = "",
    node_shape' = "",
    node_handler' = "",
    graph_tried' = false,
    given_nodes' = [],
    given_edges' = [],
    outcome' = Untried,
    graph_nodes' = [],
    graph_edges' = [],
    graph_errors' = [],
  }

  action createNode = {
    nondet id = IDS.oneOf()
    nondet label_text = LABEL_TEXTS.oneOf()
    nondet shape_text = SHAPE_SAMPLES.keys().union(Set("")).oneOf()
    nondet type_text = TYPE_TEXTS.oneOf()
    all {
      given_shape' = shape_text,
      given_type' = type_text,
      node_id' = id,
      node_label' = label_text,
      node_display_name' = displayNameOf(id, label_text),
      node_shape' = shapeName(shapeOf(shape_text)),
      node_handler' = resolveNodeHandlerName(type_text, shapeOf(shape_text)),
      graph_tried' = graph_tried,
      given_nodes' = given_nodes,
      given_edges' = given_edges,
      outcome' = outcome,
      graph_nodes' = graph_nodes,
      graph_edges' = graph_edges,
      graph_errors' = graph_errors,
    }
  }

  // node は 0〜3個、辺は 0〜2本。3つの id から選ぶので、重なりも、node のない id を指す辺も出る。
  action createGraph = {
    nondet node_count = 0.to(3).oneOf()
    nondet id1 = IDS.oneOf()
    nondet id2 = IDS.oneOf()
    nondet id3 = IDS.oneOf()
    nondet label1 = LABEL_TEXTS.oneOf()
    nondet label2 = LABEL_TEXTS.oneOf()
    nondet label3 = LABEL_TEXTS.oneOf()
    nondet edge_count = 0.to(2).oneOf()
    nondet edge1 = EDGES.oneOf()
    nondet edge2 = EDGES.oneOf()
    val nodes = [
      { id: id1, label: label1 },
      { id: id2, label: label2 },
      { id: id3, label: label3 },
    ].slice(0, node_count)
    val edges = [edge1, edge2].slice(0, edge_count)
    val errors = graphErrors(nodes, edges)
    val built = errors == []
    all {
      graph_tried' = true,
      given_nodes' = nodes,
      given_edges' = edges,
      outcome' = if (built) Built else Rejected,
      graph_nodes' = if (built) nodes else [],
      graph_edges' = if (built) edges else [],
      graph_errors' = errors,
      given_shape' = given_shape,
      given_type' = given_type,
      node_id' = node_id,
      node_label' = node_label,
      node_display_name' = node_display_name,
      node_shape' = node_shape,
      node_handler' = node_handler,
    }
  }

  action step = any { createNode, createGraph }

  // 不変条件は、上の規則の関数を使わずに書く。規則を壊したときに、不変条件まで一緒に壊れないようにするため。

  // 1つの Graph の中で、node の識別子は重ならない。
  val nodeIdsAreDistinct =
    graph_nodes.indices().forall(i => graph_nodes.indices().forall(j =>
      graph_nodes[i].id == graph_nodes[j].id implies i == j))

  // 辺の両端は、その Graph にある node を指す。
  val edgeEndsAreNodes =
    graph_edges.indices().forall(e => and {
      graph_nodes.indices().exists(i => graph_nodes[i].id == graph_edges[e].from),
      graph_nodes.indices().exists(i => graph_nodes[i].id == graph_edges[e].to),
    })

  // 渡された node と辺を、足さず、捨てず、書き換えず、並べ替えない。
  val graphKeepsGivenNodesAndEdges =
    outcome == Built implies (graph_nodes == given_nodes and graph_edges == given_edges)

  // 作ろうとした後は、必ず「作れた」か「拒んだ」になる。
  val triedGraphIsBuiltOrRejected = graph_tried iff (outcome == Built or outcome == Rejected)

  // 作れないときは必ず理由があり、Graph はない。作れたときは理由がない。
  val rejectionHasReasons = and {
    (outcome == Rejected) iff (graph_errors.length() > 0),
    outcome != Built implies (graph_nodes == [] and graph_edges == []),
  }

  // 挙げた理由はどれも、渡された並びに実際にある。正しい並びを拒まない。
  val reasonsAreTrue =
    graph_errors.indices().forall(k => match graph_errors[k] {
      | DuplicateNode(id) => given_nodes.indices().exists(i => given_nodes.indices().exists(j =>
          i != j and given_nodes[i].id == id and given_nodes[j].id == id))
      | MissingSource(edge) => and {
          given_edges.indices().exists(e => given_edges[e] == edge),
          given_nodes.indices().forall(i => given_nodes[i].id != edge.from),
        }
      | MissingTarget(edge) => and {
          given_edges.indices().exists(e => given_edges[e] == edge),
          given_nodes.indices().forall(i => given_nodes[i].id != edge.to),
        }
    })

  // 最初の1件で止めず、当てはまる理由を全部挙げる。
  val reasonsAreComplete = and {
    given_nodes.indices().forall(i => given_nodes.indices().forall(j =>
      (i != j and given_nodes[i].id == given_nodes[j].id) implies
        graph_errors.indices().exists(k => graph_errors[k] == DuplicateNode(given_nodes[i].id)))),
    given_edges.indices().forall(e => and {
      given_nodes.indices().exists(i => given_nodes[i].id == given_edges[e].from) or
        graph_errors.indices().exists(k => graph_errors[k] == MissingSource(given_edges[e])),
      given_nodes.indices().exists(i => given_nodes[i].id == given_edges[e].to) or
        graph_errors.indices().exists(k => graph_errors[k] == MissingTarget(given_edges[e])),
    }),
  }

  // 端の node がない辺は、1本ごとに1件ずつ挙げる。同じ辺が2本あれば2件になる。端の node があれば0件。
  val missingEndsAreReportedPerEdge =
    given_edges.indices().forall(e => {
      val edge = given_edges[e]
      val edge_count = given_edges.indices().filter(i => given_edges[i] == edge).size()
      val source_exists = given_nodes.indices().exists(i => given_nodes[i].id == edge.from)
      val target_exists = given_nodes.indices().exists(i => given_nodes[i].id == edge.to)
      and {
        graph_errors.indices().filter(k => graph_errors[k] == MissingSource(edge)).size() == (if (source_exists) 0 else edge_count),
        graph_errors.indices().filter(k => graph_errors[k] == MissingTarget(edge)).size() == (if (target_exists) 0 else edge_count),
      }
    })

  // 同じ id の重なりは、node がいくつあっても1回だけ挙げる。
  val duplicateNodeIsReportedOnce =
    graph_errors.indices().forall(i => graph_errors.indices().forall(j =>
      match graph_errors[i] {
        | DuplicateNode(_) => graph_errors[i] == graph_errors[j] implies i == j
        | MissingSource(_) => true
        | MissingTarget(_) => true
      }))

  // 作った Node には、表示の名前、形、handler が必ずある。
  val nodeIsComplete =
    node_id != "" implies (node_display_name != "" and node_shape != "" and node_handler != "")

  // 表示の名前は、label があれば label、なければ id。
  val displayNameIsLabelOrId = and {
    node_label != "" implies node_display_name == node_label,
    node_label == "" implies node_display_name == node_id,
  }

  // type を書いたら、その名前が handler になる。
  val writtenTypeIsHandler = given_type != "" implies node_handler == given_type

  // 形は、書いたら書いたとおり、書かなければ box。
  val shapeIsGivenOrBox = and {
    given_shape != "" implies node_shape == given_shape,
    (node_id != "" and given_shape == "") implies node_shape == "box",
  }

  val graphInvariant = and {
    nodeIdsAreDistinct,
    edgeEndsAreNodes,
    graphKeepsGivenNodesAndEdges,
    triedGraphIsBuiltOrRejected,
    rejectionHasReasons,
    reasonsAreTrue,
    reasonsAreComplete,
    missingEndsAreReportedPerEdge,
    duplicateNodeIsReportedOnce,
    nodeIsComplete,
    displayNameIsLabelOrId,
    writtenTypeIsHandler,
    shapeIsGivenOrBox,
  }
}
