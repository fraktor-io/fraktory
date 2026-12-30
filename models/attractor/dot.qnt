// DOT の文の並びから node と辺を作る規則の参照モデル。設計は docs/design/attractor-dot.md にある。
// - 文と同じ順、同じ数、同じ行で、node と辺を並べる規則
// - 属性を調べ、書かれていない属性と空の属性を既定値にする規則（仕様 §2.6、§2.7）
// - 最初の問題の行と理由を返す規則
// 文字列、コメント、区切りの規則は持たない。Quint は文字列を等しいかしか比べられないので、PBT と Lean で守る。
// 対応しない構文は、行番号だけの値 given_syntax_line で表す。どの構文を拒むかは、Rust の例のテストで守る。
// 検査は1手で足りる。どの変数の値も、その手の入力だけで決まる。
module dot {
  import types.* from "./types"
  import value_rules.shapeName from "./value_rules"
  import value_rules.resolveNodeHandlerName from "./value_rules"

  type Attribute = { line: int, name: str, value: str }
  type Statement =
    | NodeStatement({ line: int, id: NodeId, attributes: List[Attribute] })
    | EdgeStatement({ line: int, from: NodeId, to: NodeId, attributes: List[Attribute] })
  // label の "" は、label がないことを表す。
  type ParsedNode = { line: int, id: NodeId, label: str, shape: str, handler: str }
  type ParsedEdge = { line: int, from: NodeId, to: NodeId, label: str }
  // NoReason は、誤りがないことを表すテスト用の値で、行は 0 にする。
  type Reason = NoReason | UnsupportedSyntax | UnsupportedAttribute(str) | DuplicateAttribute(str) | InvalidShape(str)
  type ReadError = { line: int, reason: Reason }
  // Untried は、まだ読んでいないことを表すテスト用の値。
  type Outcome = Untried | Read | Rejected

  pure val IDS: Set[NodeId] = Set("a", "b")
  pure val NODE_ATTRIBUTES: Set[str] = Set("label", "shape", "type")
  pure val EDGE_ATTRIBUTES: Set[str] = Set("label")
  // prompt は、どの文でも対応しない名前。star は、表にない形。
  pure val ATTRIBUTE_SAMPLES: Set[(str, str)] =
    tuples(Set("label", "shape", "type", "prompt"), Set("", "hexagon", "star"))
  pure val SHAPE_SAMPLES: str -> Shape = Map("hexagon" -> Hexagon)
  pure val NO_ERROR: ReadError = { line: 0, reason: NoReason }

  pure def attributesOf(statement: Statement): List[Attribute] = match statement {
    | NodeStatement(node) => node.attributes
    | EdgeStatement(edge) => edge.attributes
  }

  pure def supportedNames(statement: Statement): Set[str] = match statement {
    | NodeStatement(_) => NODE_ATTRIBUTES
    | EdgeStatement(_) => EDGE_ATTRIBUTES
  }

  // 名前の問題を、書かれた順に見る。同じ名前は、値が空でも2つ目で拒む。
  pure def nameError(statement: Statement): ReadError =
    attributesOf(statement).foldl({ seen: Set(), error: NO_ERROR }, (acc, attribute) =>
      if (acc.error.line != 0) acc
      else if (not(attribute.name.in(supportedNames(statement))))
        { ...acc, error: { line: attribute.line, reason: UnsupportedAttribute(attribute.name) } }
      else if (attribute.name.in(acc.seen))
        { ...acc, error: { line: attribute.line, reason: DuplicateAttribute(attribute.name) } }
      else { ...acc, seen: acc.seen.union(Set(attribute.name)) }).error

  pure def shapeError(statement: Statement): ReadError =
    attributesOf(statement).foldl(NO_ERROR, (error, attribute) =>
      if (error.line == 0 and attribute.name == "shape" and not(attribute.value.in(SHAPE_SAMPLES.keys())))
        { line: attribute.line, reason: InvalidShape(attribute.value) }
      else error)

  // 1つの文の中では、名前の問題を先に、形の値を後に見る。
  pure def statementError(statement: Statement): ReadError = {
    val error = nameError(statement)
    if (error.line != 0) error else shapeError(statement)
  }

  // 読めた文の問題を先に返す。なければ、その後ろの構文の問題を返す。
  pure def readError(statements: List[Statement], syntax_line: int): ReadError = {
    val error = statements.foldl(NO_ERROR, (error, statement) =>
      if (error.line != 0) error else statementError(statement))
    if (error.line == 0 and syntax_line != 0) { line: syntax_line, reason: UnsupportedSyntax } else error
  }

  // 書かれていない属性は、空の属性と同じ ""。
  pure def valueOf(attributes: List[Attribute], name: str): str =
    attributes.foldl("", (value, attribute) => if (attribute.name == name) attribute.value else value)

  pure def shapeOf(shape_text: str): Shape =
    if (shape_text.in(SHAPE_SAMPLES.keys())) SHAPE_SAMPLES.get(shape_text) else Box

  pure def parsedNodes(statements: List[Statement]): List[ParsedNode] =
    statements.foldl([], (nodes, statement) => match statement {
      | NodeStatement(node) => {
          val shape = shapeOf(valueOf(node.attributes, "shape"))
          nodes.append({
            line: node.line,
            id: node.id,
            label: valueOf(node.attributes, "label"),
            shape: shapeName(shape),
            handler: resolveNodeHandlerName(valueOf(node.attributes, "type"), shape),
          })
        }
      | EdgeStatement(_) => nodes
    })

  pure def parsedEdges(statements: List[Statement]): List[ParsedEdge] =
    statements.foldl([], (edges, statement) => match statement {
      | NodeStatement(_) => edges
      | EdgeStatement(edge) =>
          edges.append({ line: edge.line, from: edge.from, to: edge.to, label: valueOf(edge.attributes, "label") })
    })

  // 直前に読んだ文の並び。構文の問題があれば、その前までの文。
  var given_statements: List[Statement]
  // 文の並びの後ろにある構文の問題の行。なければ 0。
  var given_syntax_line: int
  // 直前の結果。node と辺は Read のときだけあり、ほかでは空の並びにする。
  var outcome: Outcome
  var read_nodes: List[ParsedNode]
  var read_edges: List[ParsedEdge]
  var read_error: ReadError

  action init = all {
    given_statements' = [],
    given_syntax_line' = 0,
    outcome' = Untried,
    read_nodes' = [],
    read_edges' = [],
    read_error' = NO_ERROR,
  }

  // 文 position を statementLine の行から書き、属性をその下に1行に1つずつ書く。行が重ならないので、どの行を返したかが分かる。
  pure def statementLine(position: int): int = 2 + 3 * position

  pure def sampleStatement(
    position: int, is_edge: bool, id: NodeId, target: NodeId, count: int, first: (str, str), second: (str, str)
  ): Statement = {
    val line = statementLine(position)
    val attributes = [
      { line: line + 1, name: first._1, value: first._2 },
      { line: line + 2, name: second._1, value: second._2 },
    ].slice(0, count)
    if (is_edge) EdgeStatement({ line: line, from: id, to: target, attributes: attributes })
    else NodeStatement({ line: line, id: id, attributes: attributes })
  }

  // 文は 0〜3個、属性は1つの文に 0〜2個。2つの id から選ぶので、同じ node の2回目も、宣言のない node を指す辺も出る。
  action read = {
    nondet statement_count = 0.to(3).oneOf()
    nondet has_syntax_error = Set(true, false).oneOf()
    nondet is_edge1 = Set(true, false).oneOf()
    nondet is_edge2 = Set(true, false).oneOf()
    nondet is_edge3 = Set(true, false).oneOf()
    nondet id1 = IDS.oneOf()
    nondet id2 = IDS.oneOf()
    nondet id3 = IDS.oneOf()
    nondet to1 = IDS.oneOf()
    nondet to2 = IDS.oneOf()
    nondet to3 = IDS.oneOf()
    nondet count1 = 0.to(2).oneOf()
    nondet count2 = 0.to(2).oneOf()
    nondet count3 = 0.to(2).oneOf()
    nondet first1 = ATTRIBUTE_SAMPLES.oneOf()
    nondet first2 = ATTRIBUTE_SAMPLES.oneOf()
    nondet first3 = ATTRIBUTE_SAMPLES.oneOf()
    nondet second1 = ATTRIBUTE_SAMPLES.oneOf()
    nondet second2 = ATTRIBUTE_SAMPLES.oneOf()
    nondet second3 = ATTRIBUTE_SAMPLES.oneOf()
    val statements = [
      sampleStatement(0, is_edge1, id1, to1, count1, first1, second1),
      sampleStatement(1, is_edge2, id2, to2, count2, first2, second2),
      sampleStatement(2, is_edge3, id3, to3, count3, first3, second3),
    ].slice(0, statement_count)
    val syntax_line = if (has_syntax_error) statementLine(statement_count) else 0
    val error = readError(statements, syntax_line)
    val accepted = error.line == 0
    all {
      given_statements' = statements,
      given_syntax_line' = syntax_line,
      outcome' = if (accepted) Read else Rejected,
      read_nodes' = if (accepted) parsedNodes(statements) else [],
      read_edges' = if (accepted) parsedEdges(statements) else [],
      read_error' = error,
    }
  }

  action step = any { read }

  // 不変条件は、上の規則の関数を使わずに書く。規則を壊したときに、不変条件まで一緒に壊れないようにするため。
  // attributesOf は、文から属性の並びを取り出すだけなので使う。

  def isNodeStatement(i: int): bool = match given_statements[i] {
    | NodeStatement(_) => true
    | EdgeStatement(_) => false
  }

  // 文 i より前にある、同じ種類の文の数。
  def sameKindBefore(i: int): int =
    given_statements.indices().filter(j => j < i and isNodeStatement(j) == isNodeStatement(i)).size()

  // 文 i の属性 k の名前に問題があるか。対応しない名前か、同じ文に前からある名前。
  def hasBadName(i: int, k: int): bool = {
    val attributes = attributesOf(given_statements[i])
    val name = attributes[k].name
    or {
      name == "prompt",
      not(isNodeStatement(i)) and name != "label",
      attributes.indices().exists(j => j < k and attributes[j].name == name),
    }
  }

  def hasBadShape(i: int, k: int): bool = {
    val attribute = attributesOf(given_statements[i])[k]
    attribute.name == "shape" and attribute.value != "hexagon"
  }

  def isBadStatement(i: int): bool =
    attributesOf(given_statements[i]).indices().exists(k => hasBadName(i, k) or hasBadShape(i, k))

  // node は、node の文と同じ順、同じ数、同じ行、同じ id で並ぶ。
  val nodesFollowStatements = outcome == Read implies and {
    read_nodes.length() == given_statements.indices().filter(i => isNodeStatement(i)).size(),
    given_statements.indices().forall(i => match given_statements[i] {
      | NodeStatement(node) =>
          read_nodes[sameKindBefore(i)].line == node.line and read_nodes[sameKindBefore(i)].id == node.id
      | EdgeStatement(_) => true
    }),
  }

  // 辺は、辺の文と同じ順、同じ数、同じ行、同じ両端で並ぶ。
  val edgesFollowStatements = outcome == Read implies and {
    read_edges.length() == given_statements.indices().filter(i => not(isNodeStatement(i))).size(),
    given_statements.indices().forall(i => match given_statements[i] {
      | NodeStatement(_) => true
      | EdgeStatement(edge) => {
          val read_edge = read_edges[sameKindBefore(i)]
          read_edge.line == edge.line and read_edge.from == edge.from and read_edge.to == edge.to
        }
    }),
  }

  // 書いた値はそのまま残る。空の label と type は書かないのと同じ。形を書かなければ box。
  val emptyTextMeansUnwritten = outcome == Read implies given_statements.indices().forall(i => {
    val attributes = attributesOf(given_statements[i])
    def writes(name: str, value: str): bool =
      attributes.indices().exists(k => attributes[k].name == name and attributes[k].value == value)
    def writesText(name: str): bool =
      attributes.indices().exists(k => attributes[k].name == name and attributes[k].value != "")
    match given_statements[i] {
      | NodeStatement(_) => {
          val node = read_nodes[sameKindBefore(i)]
          and {
            if (writesText("label")) writes("label", node.label) else node.label == "",
            node.shape == (if (writes("shape", "hexagon")) "hexagon" else "box"),
            if (writesText("type")) writes("type", node.handler)
            else node.handler == (if (writes("shape", "hexagon")) "wait.human" else "codergen"),
          }
        }
      | EdgeStatement(_) => {
          val edge = read_edges[sameKindBefore(i)]
          if (writesText("label")) writes("label", edge.label) else edge.label == ""
        }
    }
  })

  // 同じ id の node の文が2つあれば、node も2つになる。上書きも併合もしない。
  val repeatedNodesAreKept = outcome == Read implies IDS.forall(id =>
    read_nodes.indices().filter(n => read_nodes[n].id == id).size() ==
      given_statements.indices().filter(i => match given_statements[i] {
        | NodeStatement(node) => node.id == id
        | EdgeStatement(_) => false
      }).size())

  // 辺だけに出る id の node を足さない。
  val undeclaredEndsAreNotAdded = read_nodes.indices().forall(n =>
    given_statements.indices().exists(i => match given_statements[i] {
      | NodeStatement(node) => node.id == read_nodes[n].id
      | EdgeStatement(_) => false
    }))

  // 問題が1つでもあれば拒み、1つもなければ読める。読んだ後は、必ずどちらかになる。
  val problemsAreRejected = outcome != Untried implies {
    val has_problem = given_syntax_line != 0 or given_statements.indices().exists(i => isBadStatement(i))
    if (has_problem) outcome == Rejected else outcome == Read
  }

  // 拒んだときだけ誤りがあり、そのとき node も辺もない。
  val rejectionHasNoGraph = and {
    (outcome == Rejected) iff (read_error.line != 0),
    (read_error.line == 0) iff (read_error.reason == NoReason),
    outcome != Read implies (read_nodes == [] and read_edges == []),
  }

  // 挙げた行と理由は、最初の問題の文のもの。文の中では名前の問題が先で、同じ種類の問題は先に書いたものを挙げる。
  val firstProblemIsReported = outcome == Rejected implies match read_error.reason {
    | NoReason => false
    | UnsupportedSyntax => and {
        read_error.line == given_syntax_line,
        given_statements.indices().forall(i => not(isBadStatement(i))),
      }
    | UnsupportedAttribute(name) => given_statements.indices().exists(i => {
        val attributes = attributesOf(given_statements[i])
        and {
          given_statements.indices().forall(j => j < i implies not(isBadStatement(j))),
          attributes.indices().exists(k => and {
            attributes[k].line == read_error.line,
            attributes[k].name == name,
            name == "prompt" or (not(isNodeStatement(i)) and name != "label"),
            attributes.indices().forall(j => j < k implies not(hasBadName(i, j))),
          }),
        }
      })
    | DuplicateAttribute(name) => given_statements.indices().exists(i => {
        val attributes = attributesOf(given_statements[i])
        and {
          given_statements.indices().forall(j => j < i implies not(isBadStatement(j))),
          attributes.indices().exists(k => and {
            attributes[k].line == read_error.line,
            attributes[k].name == name,
            attributes.indices().exists(j => j < k and attributes[j].name == name),
            attributes.indices().forall(j => j < k implies not(hasBadName(i, j))),
          }),
        }
      })
    | InvalidShape(value) => given_statements.indices().exists(i => {
        val attributes = attributesOf(given_statements[i])
        and {
          given_statements.indices().forall(j => j < i implies not(isBadStatement(j))),
          attributes.indices().forall(k => not(hasBadName(i, k))),
          attributes.indices().exists(k =>
            attributes[k].line == read_error.line and attributes[k].value == value and hasBadShape(i, k)),
        }
      })
  }

  val dotInvariant = and {
    nodesFollowStatements,
    edgesFollowStatements,
    emptyTextMeansUnwritten,
    repeatedNodesAreKept,
    undeclaredEndsAreNotAdded,
    problemsAreRejected,
    rejectionHasNoGraph,
    firstProblemIsReported,
  }
}
