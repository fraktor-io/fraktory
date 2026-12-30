# Attractor の Graph、Node、Edge、Pipeline

ワークフローのグラフを表す `fraktory_domain::attractor` の型の設計です。要求は [attractor.md](../requirements/attractor.md)、参照モデルは [`models/attractor/graph.qnt`](../../models/attractor/graph.qnt) と [`models/attractor/pipeline.qnt`](../../models/attractor/pipeline.qnt) にあります。`Pipeline` と `PipelineError` の実装は [`pipeline.rs`](../../crates/fraktory-domain/src/attractor/pipeline.rs) と [`pipeline_error.rs`](../../crates/fraktory-domain/src/attractor/pipeline_error.rs) にあります（#197）。Lean の証明は [lean-verification.md](../lean-verification.md) にあります。型付きグラフ正本と正規化 JSON に関する将来構想メモは [workflow-graph-concept.md](workflow-graph-concept.md) にあります。

## 3つの段階と型

| 段階 | 型 | 分かっていること | 置き場所 |
| --- | --- | --- | --- |
| 読んだ直後の内容 | DOT を読む側の型。中身は `Node` と `Edge` の並びと行の番号 | 1つずつの node と辺は正しい。並びとしては、id の重なりも、行き先のない辺もありうる | `fraktory-domain` の外（#196） |
| グラフ | `Graph` | node の id が重ならず、辺の両端がある | `attractor::Graph` |
| 開始と終端、つながりを確かめたワークフロー | `Pipeline` | `Graph` であり、開始と終端が1つずつ決まり、#197 の6つの規則をすべて満たす。条件式や stylesheet の誤りは、まだ残りうる | `attractor`（#197） |

読んだ直後の内容と `Graph` を別の型にするのは、同じ型にすると、id の重なりや行き先のない辺を確かめたかどうかが型に残らず、使う側が調べ直すことになるためです。`Graph` と `Pipeline` も分けます。「辺が node を指す」のはグラフとして成り立つ条件で、「開始と終端がある」のはワークフローとして進めるための条件だからです。分けることで、`Pipeline` からは開始と終端の node を `Option` なしで取り出せます。

`Graph` は途中の状態ではありません。開始の node がまだないワークフローも、node と辺のつながりとしては正しいグラフです。実行には `Pipeline` が要り、条件式や stylesheet の検査も、実行の前に別に通します。

## 型

```rust
pub struct Node { /* id, label, shape, handler */ }
impl Node {
  pub fn new(id: NodeId, label: Option<NodeLabel>, shape: Option<Shape>, handler_type: Option<HandlerType>) -> Self;
  pub const fn id(&self) -> &NodeId;
  pub const fn label(&self) -> Option<&NodeLabel>;
  pub fn display_name(&self) -> &str;
  pub const fn shape(&self) -> Shape;
  pub const fn handler(&self) -> &HandlerType;
}

pub struct Edge { /* from, to, label */ }
impl Edge {
  pub const fn new(from: NodeId, to: NodeId, label: Option<EdgeLabel>) -> Self;
  pub const fn from(&self) -> &NodeId;
  pub const fn to(&self) -> &NodeId;
  pub const fn label(&self) -> Option<&EdgeLabel>;
}

pub struct Graph { /* nodes: Vec<Node>, edges: Vec<Edge> */ }
impl Graph {
  pub fn new(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<Self, Vec<GraphError>>;
  pub fn nodes(&self) -> &[Node];
  pub fn edges(&self) -> &[Edge];
}

pub enum GraphError {
  DuplicateNode(NodeId),
  MissingSource(Edge),
  MissingTarget(Edge),
}
```

- **Node** は、ワークフローの1つの仕事です。`shape` がなければ `box` とし、`handler` は `HandlerType::resolve` で決めて、`type` を `shape` より優先します。`display_name()` は、label があれば label、なければ id を返します。`label()` が `Option` なのは、`prompt_on_llm_nodes` の規則（§7.2）が、空でない label があるかを見るためです。`shape` と `type` が書かれていたかは残しません。`type_known` の規則（§7.2）は書かれた `type` の名前を調べますが、その名前は `handler()` に残ります。区別できなくなるのは、`shape` から決まる handler と同じ名前を書いたときだけで、その名前は組み込みの handler なので、知らない名前にはなりません。`display_name()` のために `NodeId` に `as_str()` を足します。
- **Edge** は、node から node への向きのある線です。両端は id で持ちます。1本の辺だけでは、その id の node があるかを決められないので、それを確かめるのは `Graph` です。
- **Graph** は、node と辺の全体です。並びは渡された順のまま持ちます。辺を選ぶ規則（§3.3）が「最初に合う辺」を使い、#198 の表示の順も変わらないようにするためです。
- **NodeLabel** と **EdgeLabel** は、空でない文字列です。`parse` は、空なら `ParseNodeLabelError::Empty`、`ParseEdgeLabelError::Empty` を返します。node の label は表示の名前、辺の label は行き先を選ぶ鍵でもある（§2.7）ので、取り違えないように型を分けます。DOT の `label=""` は、書かれていないのと同じに扱います（理由は要求 `req~attractor-dot-node-attributes~1` の補足）。`None` にするのは、ほかの値と同じくドメインの外の仕事です。

フィールドはどれも公開しません。ファイルは、公開の型ごとに `src/attractor/` の直下に1つずつ置きます。ほかの値オブジェクトと同じ、Attractor の仕様の言葉だからです。

## 不変条件

| 条件 | 守る場所 | モデルの不変条件 |
| --- | --- | --- |
| Node には、表示の名前、形、handler が必ずある | `Node::new` | `nodeIsComplete` |
| 表示の名前は、label があれば label、なければ id | `Node::display_name` | `displayNameIsLabelOrId` |
| `type` を書いたら、その名前が handler になる | `Node::new` | `writtenTypeIsHandler` |
| 形は、書いたら書いたとおり、書かなければ `box` | `Node::new` | `shapeIsGivenOrBox` |
| 1つの Graph の中で、node の id は重ならない | `Graph::new` | `nodeIdsAreDistinct` |
| 辺の両端は、その Graph にある node を指す | `Graph::new` | `edgeEndsAreNodes` |
| 渡された node と辺を、足さず、捨てず、書き換えず、並べ替えない | `Graph::new` | `graphKeepsGivenNodesAndEdges` |
| 作ろうとした後は、必ず「作れた」か「拒んだ」になる | `Graph::new` | `triedGraphIsBuiltOrRejected` |
| 作れないときは理由が1つ以上あり、Graph はない。作れたときは理由がない | `Graph::new` | `rejectionHasReasons` |
| 挙げた理由は、渡された並びに実際にある | `Graph::new` | `reasonsAreTrue` |
| 当てはまる理由を全部挙げる | `Graph::new` | `reasonsAreComplete` |
| 端の node がない辺は、1本ごとに1件ずつ挙げる。同じ辺が2本あれば2件 | `Graph::new` | `missingEndsAreReportedPerEdge` |
| 同じ id の重なりは1回だけ挙げる | `Graph::new` | `duplicateNodeIsReportedOnce` |

理由を全部返すのは、#197 が、最初の1件で止めずに診断をまとめて返すためです。順序は、node の重なり（2つ目が現れた順）、次に辺を渡された順で、1本の辺の中では出どころ、行き先の順です。

次のものは、グラフとしては正しいので `Graph` が受け入れます。

- 同じ2つの node を結ぶ複数の辺。label や、後で足す条件が違えば、別の道になるためです。
- 自分に戻る辺と、ループ。
- node が1つもないグラフ。開始の node がないので、`Pipeline` にはなりません。

## 使う側の例

### DOT を読む（#196）

```rust
fn read_node(id: &str, label: Option<&str>, shape: Option<&str>, handler_type: Option<&str>) -> Result<Node, ReadError> {
  Ok(Node::new(
    NodeId::parse(id).map_err(ReadError::Id)?,
    label.filter(|text| !text.is_empty()).map(NodeLabel::parse).transpose().map_err(ReadError::Label)?,
    shape.map(Shape::parse).transpose().map_err(ReadError::Shape)?,
    handler_type.filter(|text| !text.is_empty()).map(HandlerType::parse).transpose().map_err(ReadError::Type)?,
  ))
}
```

読む側は `Node` と `Edge` を並べるだけで、`Graph` は作りません。同じ node を2回書いたときに、読む側が行の番号を付けて拒否しても、そのまま渡して `DuplicateNode` で拒否しても、ここの型は変わりません。DOT を読む側は、重なる node をそのまま渡し、知らない `shape` を拒否します（[attractor-dot.md](attractor-dot.md)）。

### 開始と終端を確かめる（#197）

```rust
match Pipeline::new(nodes, edges) {
  | Ok(pipeline) => run_from(pipeline.start()),
  | Err(errors) => {
    for error in &errors {
      eprintln!("ERROR {}: {error}", error.rule());
    }
  },
}
```

`Pipeline::new` は、`Graph` ではなく node と辺の並びを受け取ります。`Graph` を受け取る形にすると、行き先のない辺があるだけで `Graph` が作れず、開始の node がないことを同時に知らせられません。

### 表示する（#198）

```rust
for node in pipeline.graph().nodes() {
  println!("{} {}", node.id(), node.handler());
  for edge in pipeline.graph().edges().iter().filter(|edge| edge.from() == node.id()) {
    println!("  -> {}", edge.to());
  }
}
```

## Pipeline と PipelineError

```rust
pub struct Pipeline { /* graph: Graph, start: usize, exit: usize */ }
impl Pipeline {
  pub fn new(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<Self, Vec<PipelineError>>;
  pub const fn graph(&self) -> &Graph;
  pub fn start(&self) -> &Node;
  pub fn exit(&self) -> &Node;
}

pub enum PipelineError {
  Graph(GraphError),
  MissingStart,
  MultipleStarts(Vec<NodeId>),
  MissingExit,
  MultipleExits(Vec<NodeId>),
  UnreachableNode(NodeId),
  StartHasIncoming(Edge),
  ExitHasOutgoing(Edge),
}
impl PipelineError {
  pub const fn rule(&self) -> &'static str;
  pub fn nodes(&self) -> &[NodeId];
  pub const fn edge(&self) -> Option<&Edge>;
}
impl fmt::Display for PipelineError { /* 直し方まで書いた文 */ }
```

- **Pipeline** は、開始と終端を `graph.nodes()` の中の位置で持ちます。`Node` を複製して持つと、`graph` の中の node と食い違う値を作れてしまうためです。位置は公開せず、範囲内にあることは `Pipeline::new` が守ります。`start()` と `exit()` は `Option` を返しません。
- **PipelineError** は、Pipeline を作れない理由の1件です。どれも `ERROR` なので、重さを表す型は足しません。`WARNING` の規則を入れるときに、仕様の `Diagnostic` と一緒に決めます。
- `nodes()` は理由に関わる node の id を返します。`MultipleStarts` と `MultipleExits` は候補の全部、`UnreachableNode` と `Graph(DuplicateNode)` は1つ、ほかは空です。`edge()` は、`StartHasIncoming`、`ExitHasOutgoing`、`Graph` の `MissingSource` と `MissingTarget` で、その辺を返します。
- `Display` は規則の名前を含まない英語の文を書きます。候補が複数あるときは、候補の id を全部並べ、直し方を添えます。

```text
exactly one exit node is required, but 2 nodes match: done, exit. A node matches by shape Msquare or by identifier exit or end. Rename or change the shape of the nodes that are not the exit node.
```

### 開始と終端の決め方

形か識別子のどちらかが合う node を全部数え、ちょうど1つでなければ誤りにします。

| | 形 | 識別子 |
| --- | --- | --- |
| 開始 | `Mdiamond` | `start`、`Start` |
| 終端 | `Msquare` | `exit`、`end` |

- 識別子は大文字と小文字まで一致するものだけを数えます。`Exit` と `End` は終端に当てはまりません。仕様の表のとおりです。
- 形と識別子の両方が合う node は1つと数えます。`done [shape=Msquare]` と、形を書いていない `exit` があれば、2つと数えて誤りにします。
- §7.2 の「or」をそのまま読んだ決め方です。形を先に見て、なければ識別子を見る決め方より厳しいので、後で緩めても、通っていたファイルは通ります。代わりに、終端が形で決まっていても、`exit` という名前の普通の node は置けません。
- 1つの node が開始と終端を兼ねるグラフは受け入れます。出る辺も入る辺も持てないので、node が1つだけのグラフになります。
- `handler()` では判断しません。名前が `exit` で形を書いていない node の handler は `codergen` で、`Msquare` の node も `type` を書けば別の handler になります。

### 規則と理由

理由は次の表の順に、最初の1件で止めずに全部返します。

| 規則の名前 | 理由 | 件数 |
| --- | --- | --- |
| `duplicate_node`（独自） | `Graph(DuplicateNode)` | 重なる id ごとに1件 |
| `edge_source_exists`（独自） | `Graph(MissingSource)` | 辺ごとに1件 |
| `edge_target_exists` | `Graph(MissingTarget)` | 辺ごとに1件 |
| `start_node` | `MissingStart`、`MultipleStarts` | 1件。候補が複数でもまとめる |
| `terminal_node` | `MissingExit`、`MultipleExits` | 1件。候補が複数でもまとめる |
| `reachability` | `UnreachableNode` | 着けない node ごとに1件 |
| `start_no_incoming` | `StartHasIncoming` | 辺ごとに1件 |
| `exit_no_outgoing` | `ExitHasOutgoing` | 辺ごとに1件 |

- `duplicate_node` と `edge_source_exists` は、仕様 §7.2 にない Fraktory 独自の名前です。
- `Graph` の理由は `Graph::new` が返す順のまま先頭に置き、`edge_target_exists` をもう一度調べることはしません。`Graph` の理由の中では、`edge_source_exists` と `edge_target_exists` が辺の順に交ざります。残りは §7.2 の表の順です。
- 開始が1つに決まらないときは、`reachability` と `start_no_incoming` を調べません。起点がないまま全部の node を「着けない」と報告しても、原因は `start_node` の1件だからです。終端が1つに決まらないときの `exit_no_outgoing` も同じです。
- 開始と終端の候補と、着けない node は、並びの要素ごとに数えます。同じ id の `start` を2回書けば、`Graph(DuplicateNode(start))` と `MultipleStarts([start, start])` の両方が出ます。
- 到達性では、行き先の node がある辺だけをたどります。`start -> ghost`、`ghost -> a` で `ghost` の node がなければ、`a` は着けない node です。
- `reachability` は、仕様の §7.2 が `ERROR`、§11.12 が警告としています。規則を定める §7.2 と要求に合わせて `ERROR` にします。

`digraph G { a; a -> b }` に当たる並びの理由は、`Graph(MissingTarget(a -> b))`、`MissingStart`、`MissingExit` の3件で、順序もこのとおりです。

### 実行エンジンへの申し送り

実行エンジン（要求 `req~attractor-engine-start-node~1` と `req~attractor-engine-terminal-node~1`）は、開始と終端を探す処理を別に書かず、`Pipeline::start()` と `Pipeline::exit()` を使います。決め方を2か所に書くと、検査を通ったのに別の node から始まる食い違いが起きうるためです。

### 不変条件

どれも `Pipeline::new` が守ります。

| 条件 | モデルの不変条件 |
| --- | --- |
| 作れた Pipeline は、`Graph` の規則と6つの規則をすべて満たす | `pipelineSatisfiesAllRules` |
| 開始と終端は、形か識別子が合うただ1つの node である | `startAndExitAreTheOnlyMatches` |
| 渡された node と辺を、足さず、捨てず、書き換えず、並べ替えない | `pipelineKeepsGivenNodesAndEdges` |
| 作ろうとした後は、必ず「作れた」か「拒んだ」になる | `triedPipelineIsBuiltOrRejected` |
| 作れないときは理由が1つ以上あり、Pipeline はない。作れたときは理由がない | `rejectionHasReasons` |
| 挙げた理由は、渡された並びに実際にある | `reasonsAreTrue` |
| 当てはまる理由を全部挙げる | `reasonsAreComplete` |
| 理由の件数が、上の表のとおりである | `reasonsAreCounted` |

## モデルと Rust の対応

| モデル | Rust |
| --- | --- |
| `createNode` と `given_shape`、`given_type`、`node_id`、`node_label`、`node_display_name`、`node_shape`、`node_handler` | `Node::new` と、その引数、`id()`、`label()`、`display_name()`、`shape()`、`handler()` の書き戻し |
| `createGraph` と `given_nodes`、`given_edges` | `Graph::new` と、その引数 |
| `graph_tried` | `Graph::new` を呼んだこと。driver が結果とは別に持つ |
| `outcome`、`graph_nodes`、`graph_edges`、`graph_errors` | `Graph::new` の結果、`nodes()`、`edges()`、`Err` の中身と順序 |

- 1つの Graph に渡す node は 0〜3個、辺は 0〜2本で、id は3種類です。理由の3種類が同時に出る組も含みます。
- `createNode` は Node の側、`createGraph` は Graph の側の値だけを新しく決め、その値はその手の入力だけで決まります。どの不変条件も片方の側だけを見るので、1手で到達できる状態を全部確かめれば足ります。両方の側を見る不変条件を足すときは、手数を見直します。
- 形と handler の対応と `type` の優先は `value_rules.qnt` の関数を使い、ここには写しません。
- モデルに持たないものは2つあります。
  - label と id の文字の規則。Quint は文字列を等しいかしか比べられないので、`parse` のテストで守ります。
  - Graph の中の node の形と handler。モデルの Graph の node は id と label だけを持つので、Graph を作るときに形や handler だけが変わる誤りは見つけられません。Rust との照合では、形と `type` が違う node を含めて比べます。
- `type` を書かないときに形から決まる handler と、理由を並べる順序は、不変条件ではなく、`node_handler`、`graph_errors` と Rust の照合で守ります。

`pipeline.qnt` と Rust の対応は次のとおりです。

| モデル | Rust |
| --- | --- |
| `createPipeline` と `given_nodes`、`given_edges` | `Pipeline::new` と、その引数 |
| `pipeline_tried` | `Pipeline::new` を呼んだこと。driver が結果とは別に持つ |
| `pipeline_outcome`、`pipeline_nodes`、`pipeline_edges`、`pipeline_errors` | `Pipeline::new` の結果、`graph()` の `nodes()` と `edges()`、`Err` の中身と順序 |
| `pipeline_start`、`pipeline_exit` | `start()` と `exit()` の id |
| `ruleOf` | `PipelineError::rule()` |

- node は 0〜4個、辺は 0〜3本です。id は `start`、`Start`、`exit`、`end`、`a`、`Exit` の6種類、形は `Mdiamond`、`Msquare`、`Box` の3種類です。`Exit` は、終端の綴りを広げすぎる誤りを見つけるために入れています。
- 到達性の不変条件は、辺を順にたどる規則の側とは別の書き方をします。「開始の id を含み、辺で閉じている宣言済みの id の集合は、どれもその id を含む」という述語 `reachable` を1つ定義し、`pipelineSatisfiesAllRules`、`reasonsAreTrue`、`reasonsAreComplete`、`reasonsAreCounted` で使います。
- 辺を4本にすると、`quint verify` が CI の制限時間に収まりません。3本では、2つの node を回る閉路を含む Pipeline（`start -> a -> b -> a` と `b -> exit`）は作れないので、この形は Rust のテストで補います。拒む側の閉路と、自分に戻る辺のある Pipeline はモデルに出ます。
- `quint verify` は、到達性の部分（`pipelineReachabilityInvariant`）とそれ以外（`pipelineRulesInvariant`）の2つに分けて流します。`pipelineSatisfiesAllRules`、`reasonsAreTrue`、`reasonsAreComplete`、`reasonsAreCounted` は、それぞれ2つの部分の論理積です。2つを合わせると、8つの不変条件の全部になります。
- `MultipleStarts` と `MultipleExits` の id は、不変条件では並びの順を見ずに過不足だけを確かめます。id の順と理由の順は、Rust との照合で守ります。
- 辺の label と、`Mdiamond`、`Msquare`、`Box` 以外の形はモデルに持ちません。
