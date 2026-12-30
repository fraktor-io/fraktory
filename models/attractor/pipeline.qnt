// Pipeline の参照モデル。設計は docs/design/attractor-graph.md にある。
// Pipeline::new が、node の並びと辺の並びから、開始と終端が1つずつ決まり、全部の node に着けるワークフローを作るか、
// 理由を全部返す規則（仕様 §7.2 の6つの規則と、Graph の規則）。
// 検査は1手で足りる。どの変数も、その手の入力だけで新しく決まる。
module pipeline {
  import types.* from "./types"
  import graph.Edge from "./graph"
  import graph.GraphError from "./graph"
  import graph.DuplicateNode from "./graph"
  import graph.MissingSource from "./graph"
  import graph.MissingTarget from "./graph"
  import graph.graphErrors from "./graph"

  // 開始と終端は形と id だけで決まるので、label は持たない。
  type FlowNode = { id: NodeId, shape: Shape }
  // MultipleStarts と MultipleExits は、形か id の合う node の id を、渡された順に全部持つ。
  type PipelineError =
    | Graph(GraphError)
    | MissingStart
    | MultipleStarts(List[NodeId])
    | MissingExit
    | MultipleExits(List[NodeId])
    | UnreachableNode(NodeId)
    | StartHasIncoming(Edge)
    | ExitHasOutgoing(Edge)
  // Untried は、まだ Pipeline を作っていないことを表すテスト用の値で、ドメインの値ではない。
  type PipelineOutcome = Untried | Built | Rejected

  // "Exit" は終端の綴りではない。綴りを広げすぎる誤りを見つけるために入れる。
  pure val IDS: Set[NodeId] = Set("start", "Start", "exit", "end", "a", "Exit")
  pure val SHAPES: Set[Shape] = Set(Mdiamond, Msquare, Box)
  // 規則は辺の label を読まないので、いつも "" にする。
  pure val EDGES: Set[Edge] = tuples(IDS, IDS).map(((source, target)) => { from: source, to: target, label: "" })

  // [qnt->req~attractor-lint-rule-start-node~1]
  pure def matchesStart(node: FlowNode): bool =
    node.shape == Mdiamond or node.id == "start" or node.id == "Start"

  // [qnt->req~attractor-lint-rule-terminal-node~1]
  // [qnt->req~attractor-handler-exit-node-by-id~1]
  pure def matchesExit(node: FlowNode): bool =
    node.shape == Msquare or node.id == "exit" or node.id == "end"

  // 形と id の両方が合う node も1つと数える。
  pure def startCandidates(nodes: List[FlowNode]): List[NodeId] =
    nodes.foldl([], (ids, node) => if (matchesStart(node)) ids.append(node.id) else ids)

  pure def exitCandidates(nodes: List[FlowNode]): List[NodeId] =
    nodes.foldl([], (ids, node) => if (matchesExit(node)) ids.append(node.id) else ids)

  // [qnt->req~attractor-lint-rule-start-node~1]
  pure def startErrors(candidates: List[NodeId]): List[PipelineError] =
    if (candidates.length() == 0) [MissingStart]
    else if (candidates.length() == 1) []
    else [MultipleStarts(candidates)]

  // [qnt->req~attractor-lint-rule-terminal-node~1]
  pure def exitErrors(candidates: List[NodeId]): List[PipelineError] =
    if (candidates.length() == 0) [MissingExit]
    else if (candidates.length() == 1) []
    else [MultipleExits(candidates)]

  pure def isNode(nodes: List[FlowNode], id: NodeId): bool =
    nodes.foldl(false, (found, node) => found or node.id == id)

  // 行き先の node がない辺はたどらない。
  pure def followEdges(nodes: List[FlowNode], edges: List[Edge], reached: Set[NodeId]): Set[NodeId] =
    edges.foldl(reached, (ids, edge) =>
      if (ids.contains(edge.from) and isNode(nodes, edge.to)) ids.union(Set(edge.to)) else ids)

  // 同じ辺を2回通らずに着けるので、辺の数だけ広げれば足りる。
  pure def reachedIds(nodes: List[FlowNode], edges: List[Edge], start: NodeId): Set[NodeId] =
    edges.foldl(Set(start), (reached, round) => followEdges(nodes, edges, reached))

  // [qnt->req~attractor-lint-rule-reachability~1]
  pure def unreachableErrors(nodes: List[FlowNode], edges: List[Edge], start: NodeId): List[PipelineError] = {
    val reached = reachedIds(nodes, edges, start)
    nodes.foldl([], (errors, node) =>
      if (reached.contains(node.id)) errors else errors.append(UnreachableNode(node.id)))
  }

  // [qnt->req~attractor-lint-rule-start-no-incoming~1]
  pure def incomingErrors(edges: List[Edge], start: NodeId): List[PipelineError] =
    edges.foldl([], (errors, edge) => if (edge.to == start) errors.append(StartHasIncoming(edge)) else errors)

  // [qnt->req~attractor-lint-rule-exit-no-outgoing~1]
  pure def outgoingErrors(edges: List[Edge], exit: NodeId): List[PipelineError] =
    edges.foldl([], (errors, edge) => if (edge.from == exit) errors.append(ExitHasOutgoing(edge)) else errors)

  // [qnt->req~attractor-lint-rule-edge-target-exists~1]
  // Graph の誤り、start_node、terminal_node、reachability、start_no_incoming、exit_no_outgoing の順に並べる。
  // 開始や終端が1つに決まらないときは、その node を起点にする規則を調べない。
  pure def pipelineErrors(nodes: List[FlowNode], edges: List[Edge]): List[PipelineError] = {
    val starts = startCandidates(nodes)
    val exits = exitCandidates(nodes)
    val graph_nodes_only = nodes.foldl([], (acc, node) => acc.append({ id: node.id, label: "" }))
    graphErrors(graph_nodes_only, edges).foldl([], (errors, error) => errors.append(Graph(error)))
      .concat(startErrors(starts))
      .concat(exitErrors(exits))
      .concat(if (starts.length() == 1) unreachableErrors(nodes, edges, starts[0]) else [])
      .concat(if (starts.length() == 1) incomingErrors(edges, starts[0]) else [])
      .concat(if (exits.length() == 1) outgoingErrors(edges, exits[0]) else [])
  }

  // 誤りごとの規則の名前。duplicate_node と edge_source_exists は、仕様 §7.2 にない Fraktory 独自の名前。
  pure def ruleOf(error: PipelineError): str = match error {
    | Graph(graph_error) => match graph_error {
        | DuplicateNode(_) => "duplicate_node"
        | MissingSource(_) => "edge_source_exists"
        | MissingTarget(_) => "edge_target_exists"
      }
    | MissingStart => "start_node"
    | MultipleStarts(_) => "start_node"
    | MissingExit => "terminal_node"
    | MultipleExits(_) => "terminal_node"
    | UnreachableNode(_) => "reachability"
    | StartHasIncoming(_) => "start_no_incoming"
    | ExitHasOutgoing(_) => "exit_no_outgoing"
  }

  // Pipeline::new を呼んだことがあるか。結果の pipeline_outcome とは別に記録する。
  var pipeline_tried: bool
  // 直前に Pipeline::new に渡した並び。
  var given_nodes: List[FlowNode]
  var given_edges: List[Edge]
  // 直前の Pipeline::new の結果。Pipeline は Built のときだけあり、ほかでは空の並びと "" にする。
  var pipeline_outcome: PipelineOutcome
  var pipeline_nodes: List[FlowNode]
  var pipeline_edges: List[Edge]
  var pipeline_start: NodeId
  var pipeline_exit: NodeId
  var pipeline_errors: List[PipelineError]

  action init = all {
    pipeline_tried' = false,
    given_nodes' = [],
    given_edges' = [],
    pipeline_outcome' = Untried,
    pipeline_nodes' = [],
    pipeline_edges' = [],
    pipeline_start' = "",
    pipeline_exit' = "",
    pipeline_errors' = [],
  }

  // node は 0〜4個、辺は 0〜3本。辺を4本にすると、quint verify が CI の制限時間に収まらない。
  // 2つの node を回る閉路を含む Pipeline は辺が4本要るので作れない。Rust のテストで補う。
  action createPipeline = {
    nondet node_count = 0.to(4).oneOf()
    nondet id1 = IDS.oneOf()
    nondet id2 = IDS.oneOf()
    nondet id3 = IDS.oneOf()
    nondet id4 = IDS.oneOf()
    nondet shape1 = SHAPES.oneOf()
    nondet shape2 = SHAPES.oneOf()
    nondet shape3 = SHAPES.oneOf()
    nondet shape4 = SHAPES.oneOf()
    nondet edge_count = 0.to(3).oneOf()
    nondet edge1 = EDGES.oneOf()
    nondet edge2 = EDGES.oneOf()
    nondet edge3 = EDGES.oneOf()
    val nodes = [
      { id: id1, shape: shape1 },
      { id: id2, shape: shape2 },
      { id: id3, shape: shape3 },
      { id: id4, shape: shape4 },
    ].slice(0, node_count)
    val edges = [edge1, edge2, edge3].slice(0, edge_count)
    val errors = pipelineErrors(nodes, edges)
    val built = errors == []
    all {
      pipeline_tried' = true,
      given_nodes' = nodes,
      given_edges' = edges,
      pipeline_outcome' = if (built) Built else Rejected,
      pipeline_nodes' = if (built) nodes else [],
      pipeline_edges' = if (built) edges else [],
      pipeline_start' = if (built) startCandidates(nodes)[0] else "",
      pipeline_exit' = if (built) exitCandidates(nodes)[0] else "",
      pipeline_errors' = errors,
    }
  }

  // any で包まないと、MBT が読む action の名前が createPipeline ではなく step になる。
  action step = any { createPipeline }

  // 不変条件は、理由を組み立てる上の関数を使わずに書く。規則を壊したときに、不変条件まで一緒に壊れないようにするため。
  // 作れた Pipeline の並びは渡された並びと同じ（pipelineKeepsGivenNodesAndEdges）なので、渡された並びの側で書く。

  // 開始、終端に当てはまる node の、並びの中の位置。
  val startPositions: Set[int] = given_nodes.indices().filter(i =>
    given_nodes[i].shape == Mdiamond or Set("start", "Start").contains(given_nodes[i].id))
  val exitPositions: Set[int] = given_nodes.indices().filter(i =>
    given_nodes[i].shape == Msquare or Set("exit", "end").contains(given_nodes[i].id))

  val startIsDecided = startPositions.size() == 1
  val exitIsDecided = exitPositions.size() == 1

  def isStartId(id: NodeId): bool = startPositions.exists(i => given_nodes[i].id == id)
  def isExitId(id: NodeId): bool = exitPositions.exists(i => given_nodes[i].id == id)

  val declaredIds: Set[NodeId] = given_nodes.indices().map(i => given_nodes[i].id)

  // 開始の id を含み、辺で閉じている宣言済みの id の集合は、どれも id を含む。開始が1つに決まるときだけ使う。
  // 行き先の node がない辺は、閉じているかを決めるときに数えない。
  def reachable(id: NodeId): bool =
    declaredIds.powerset().forall(ids => and {
      startPositions.forall(i => ids.contains(given_nodes[i].id)),
      given_edges.indices().forall(e =>
        (ids.contains(given_edges[e].from) and declaredIds.contains(given_edges[e].to)) implies
          ids.contains(given_edges[e].to)),
    } implies ids.contains(id))

  def nodeCount(id: NodeId): int = given_nodes.indices().filter(i => given_nodes[i].id == id).size()
  def edgeCount(edge: Edge): int = given_edges.indices().filter(e => given_edges[e] == edge).size()
  def errorCount(error: PipelineError): int =
    pipeline_errors.indices().filter(k => pipeline_errors[k] == error).size()
  def ruleCount(rule: str): int =
    pipeline_errors.indices().filter(k => ruleOf(pipeline_errors[k]) == rule).size()
  def isReported(error: PipelineError): bool = pipeline_errors.indices().exists(k => pipeline_errors[k] == error)

  // 上の件数と違い、あるかどうかだけを見る。Apalache では、件数を数えるより軽い。
  def isGivenEdge(edge: Edge): bool = given_edges.indices().exists(e => given_edges[e] == edge)
  def isDuplicated(id: NodeId): bool = given_nodes.indices().exists(i => given_nodes.indices().exists(j =>
    i != j and given_nodes[i].id == id and given_nodes[j].id == id))
  def hasTwo(positions: Set[int]): bool = positions.exists(i => positions.exists(j => i != j))

  // ids は、positions にある node の id を、過不足なく並べたもの。順序は見ない。
  def listsIdsAt(ids: List[NodeId], positions: Set[int]): bool = and {
    ids.length() == positions.size(),
    IDS.forall(id =>
      ids.indices().filter(k => ids[k] == id).size() == positions.filter(i => given_nodes[i].id == id).size()),
  }

  // 4つの不変条件は、到達性の部分とそれ以外に分けて書く。quint verify も2つに分けて流す。

  // 作れた Pipeline は、Graph の規則と6つの規則をすべて満たす。
  val pipelineSatisfiesOtherRules =
    pipeline_outcome == Built implies and {
      given_nodes.indices().forall(i => nodeCount(given_nodes[i].id) == 1),
      given_edges.indices().forall(e => and {
        declaredIds.contains(given_edges[e].from),
        declaredIds.contains(given_edges[e].to),
        not(isStartId(given_edges[e].to)),
        not(isExitId(given_edges[e].from)),
      }),
      startIsDecided,
      exitIsDecided,
    }
  val allNodesAreReachable =
    pipeline_outcome == Built implies given_nodes.indices().forall(i => reachable(given_nodes[i].id))
  val pipelineSatisfiesAllRules = pipelineSatisfiesOtherRules and allNodesAreReachable

  // [qnt->req~attractor-lint-rule-start-node~1]
  // [qnt->req~attractor-lint-rule-terminal-node~1]
  // [qnt->req~attractor-handler-exit-node-by-id~1]
  // 開始と終端は、形か id が合うただ1つの node である。ほかに合う node はない。
  val startAndExitAreTheOnlyMatches =
    pipeline_outcome == Built implies and {
      startPositions.size() == 1,
      startPositions.forall(i => given_nodes[i].id == pipeline_start),
      exitPositions.size() == 1,
      exitPositions.forall(i => given_nodes[i].id == pipeline_exit),
    }

  // 渡された node と辺を、足さず、捨てず、書き換えず、並べ替えない。
  val pipelineKeepsGivenNodesAndEdges =
    pipeline_outcome == Built implies (pipeline_nodes == given_nodes and pipeline_edges == given_edges)

  // 作ろうとした後は、必ず「作れた」か「拒んだ」になる。
  val triedPipelineIsBuiltOrRejected =
    pipeline_tried iff (pipeline_outcome == Built or pipeline_outcome == Rejected)

  // 作れないときは必ず理由があり、Pipeline はない。作れたときは理由がない。
  val rejectionHasReasons = and {
    (pipeline_outcome == Rejected) iff (pipeline_errors.length() > 0),
    pipeline_outcome != Built implies and {
      pipeline_nodes == [],
      pipeline_edges == [],
      pipeline_start == "",
      pipeline_exit == "",
    },
  }

  // 挙げた理由はどれも、渡された並びに実際にある。正しい並びを拒まない。
  // 理由の種類ごとに分けて書く。1つにまとめると、同じ意味でも Apalache が時間内に終わらない。
  val otherReasonsAreTrue = and {
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | Graph(error) => match error {
          | DuplicateNode(id) => isDuplicated(id)
          | _ => true
        }
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | Graph(error) => match error {
          | MissingSource(edge) => isGivenEdge(edge) and not(declaredIds.contains(edge.from))
          | _ => true
        }
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | Graph(error) => match error {
          | MissingTarget(edge) => isGivenEdge(edge) and not(declaredIds.contains(edge.to))
          | _ => true
        }
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | MissingStart => startPositions == Set()
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | MultipleStarts(ids) => hasTwo(startPositions) and listsIdsAt(ids, startPositions)
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | MissingExit => exitPositions == Set()
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | MultipleExits(ids) => hasTwo(exitPositions) and listsIdsAt(ids, exitPositions)
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | UnreachableNode(id) => startIsDecided and declaredIds.contains(id)
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | StartHasIncoming(edge) => startIsDecided and isGivenEdge(edge) and isStartId(edge.to)
      | _ => true
    }),
    pipeline_errors.indices().forall(k => match pipeline_errors[k] {
      | ExitHasOutgoing(edge) => exitIsDecided and isGivenEdge(edge) and isExitId(edge.from)
      | _ => true
    }),
  }
  // 着けないかどうかは、理由の位置ごとではなく、渡された node ごとに1回だけ確かめる。理由の id が渡された node の id であること
  // は、上で確かめている。
  val unreachableReasonsAreTrue = given_nodes.indices().forall(i =>
    isReported(UnreachableNode(given_nodes[i].id)) implies not(reachable(given_nodes[i].id)))
  val reasonsAreTrue = otherReasonsAreTrue and unreachableReasonsAreTrue

  // [qnt->req~attractor-lint-rule-start-node~1]
  // [qnt->req~attractor-lint-rule-terminal-node~1]
  // [qnt->req~attractor-lint-rule-edge-target-exists~1]
  // [qnt->req~attractor-lint-rule-start-no-incoming~1]
  // [qnt->req~attractor-lint-rule-exit-no-outgoing~1]
  // 最初の1件で止めず、当てはまる理由を全部挙げる。
  val otherReasonsAreComplete = and {
    given_nodes.indices().forall(i => {
      val id = given_nodes[i].id
      nodeCount(id) > 1 implies isReported(Graph(DuplicateNode(id)))
    }),
    given_edges.indices().forall(e =>
      declaredIds.contains(given_edges[e].from) or isReported(Graph(MissingSource(given_edges[e])))),
    given_edges.indices().forall(e =>
      declaredIds.contains(given_edges[e].to) or isReported(Graph(MissingTarget(given_edges[e])))),
    given_edges.indices().forall(e =>
      (startIsDecided and isStartId(given_edges[e].to)) implies isReported(StartHasIncoming(given_edges[e]))),
    given_edges.indices().forall(e =>
      (exitIsDecided and isExitId(given_edges[e].from)) implies isReported(ExitHasOutgoing(given_edges[e]))),
    (pipeline_tried and not(startIsDecided)) implies ruleCount("start_node") > 0,
    (pipeline_tried and not(exitIsDecided)) implies ruleCount("terminal_node") > 0,
  }
  // [qnt->req~attractor-lint-rule-reachability~1]
  val unreachableReasonsAreComplete = given_nodes.indices().forall(i =>
    (startIsDecided and not(reachable(given_nodes[i].id))) implies isReported(UnreachableNode(given_nodes[i].id)))
  val reasonsAreComplete = otherReasonsAreComplete and unreachableReasonsAreComplete

  // node の重なりは id ごとに1件、着けない node は並びの要素ごとに1件、辺の誤りは辺ごとに1件挙げる。
  // 開始と終端の数の誤りは1件にまとめる。開始や終端が1つに決まらなければ、それを起点にする規則は0件。
  val otherReasonsAreCounted = and {
    given_nodes.indices().forall(i => {
      val id = given_nodes[i].id
      errorCount(Graph(DuplicateNode(id))) == (if (nodeCount(id) > 1) 1 else 0)
    }),
    given_edges.indices().forall(e => {
      val edge = given_edges[e]
      errorCount(Graph(MissingSource(edge))) == (if (declaredIds.contains(edge.from)) 0 else edgeCount(edge))
    }),
    given_edges.indices().forall(e => {
      val edge = given_edges[e]
      errorCount(Graph(MissingTarget(edge))) == (if (declaredIds.contains(edge.to)) 0 else edgeCount(edge))
    }),
    given_edges.indices().forall(e => {
      val edge = given_edges[e]
      errorCount(StartHasIncoming(edge)) == (if (startIsDecided and isStartId(edge.to)) edgeCount(edge) else 0)
    }),
    given_edges.indices().forall(e => {
      val edge = given_edges[e]
      errorCount(ExitHasOutgoing(edge)) == (if (exitIsDecided and isExitId(edge.from)) edgeCount(edge) else 0)
    }),
    ruleCount("start_node") == (if (startIsDecided or not(pipeline_tried)) 0 else 1),
    ruleCount("terminal_node") == (if (exitIsDecided or not(pipeline_tried)) 0 else 1),
  }
  val unreachableReasonsAreCounted = given_nodes.indices().forall(i => {
    val id = given_nodes[i].id
    errorCount(UnreachableNode(id)) == (if (startIsDecided and not(reachable(id))) nodeCount(id) else 0)
  })
  val reasonsAreCounted = otherReasonsAreCounted and unreachableReasonsAreCounted

  // quint verify で流す2つ。合わせると、上の8つの不変条件の全部になる。
  val pipelineReachabilityInvariant = and {
    allNodesAreReachable,
    unreachableReasonsAreTrue,
    unreachableReasonsAreComplete,
    unreachableReasonsAreCounted,
  }
  val pipelineRulesInvariant = and {
    pipelineSatisfiesOtherRules,
    startAndExitAreTheOnlyMatches,
    pipelineKeepsGivenNodesAndEdges,
    triedPipelineIsBuiltOrRejected,
    rejectionHasReasons,
    otherReasonsAreTrue,
    otherReasonsAreComplete,
    otherReasonsAreCounted,
  }
}
