# Attractor の Graph、Node、Edge

ワークフローのグラフを表す `fraktory_domain::attractor` の型の設計です。要求は [attractor.md](../requirements/attractor.md)、参照モデルは [`models/attractor/graph.qnt`](../../models/attractor/graph.qnt) にあります。

## 3つの段階と型

| 段階 | 型 | 分かっていること | 置き場所 |
| --- | --- | --- | --- |
| 読んだ直後の内容 | DOT を読む側の型。中身は `Node` と `Edge` の並びと行の番号 | 1つずつの node と辺は正しい。並びとしては、id の重なりも、行き先のない辺もありうる | `fraktory-domain` の外（#196） |
| グラフ | `Graph` | node の id が重ならず、辺の両端がある | `attractor::Graph` |
| 開始と終端、つながりを確かめたワークフロー | `Pipeline`（仮の名前） | `Graph` であり、開始と終端が1つずつ決まり、#197 の6つの規則をすべて満たす。条件式や stylesheet の誤りは、まだ残りうる | `attractor`（#197） |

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
impl Pipeline {
  pub fn new(nodes: Vec<Node>, edges: Vec<Edge>) -> Result<Self, Vec<PipelineError>> {
    let start = find_start(&nodes);
    let exit = find_exit(&nodes);
    let flow = check_flow(&nodes, &edges); // reachability, start_no_incoming, exit_no_outgoing
    match (Graph::new(nodes, edges), start, exit) {
      | (Ok(graph), Ok(start), Ok(exit)) if flow.is_empty() => Ok(Self { graph, start, exit }),
      | (graph, start, exit) => {
        let mut errors: Vec<_> = graph.err().into_iter().flatten().map(PipelineError::Graph).collect();
        errors.extend(start.err());
        errors.extend(exit.err());
        errors.extend(flow);
        Err(errors)
      },
    }
  }
}
```

`Pipeline::new` は、`Graph` ではなく node と辺の並びを受け取ります。`Graph` を受け取る形にすると、行き先のない辺があるだけで `Graph` が作れず、開始の node がないことを同時に知らせられません。`MissingTarget` は `edge_target_exists` の診断になります。`DuplicateNode` と `MissingSource` に当たる規則は仕様の §7.2 にないので、見せ方は #197 で決めます。

### 表示する（#198）

```rust
for node in pipeline.graph().nodes() {
  println!("{} {}", node.id(), node.handler());
  for edge in pipeline.graph().edges().iter().filter(|edge| edge.from() == node.id()) {
    println!("  -> {}", edge.to());
  }
}
```

## 開始と終端の決め方が変わっても型は変わらない

形で決まる node と名前で決まる node が両方あるときの扱いは #197 で決めます。「形を先に見て、なければ名前を見る」と「形か名前のどちらかが合うものを数える」のどちらも、`Node` の `id()` と `shape()` だけで計算できます。結果を持つのは `Pipeline` で、`Node` と `Graph` は開始や終端の印を持ちません。

終端かどうかを `handler()` で判断してはいけません。名前が `exit` で形を書いていない node の handler は `codergen` で、`Msquare` の node も `type` を書けば別の handler になります。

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
