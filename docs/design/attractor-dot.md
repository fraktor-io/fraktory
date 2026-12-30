# Attractor の DOT を読む

DOT のファイルを読んで、node と辺を行番号つきで返す `fraktory-dot` の設計です。要求は [attractor.md](../requirements/attractor.md)、参照モデルは [`models/attractor/dot.qnt`](../../models/attractor/dot.qnt)、読んだ後に作るグラフの設計は [attractor-graph.md](attractor-graph.md) にあります。この文書に書いた構文と拒否の理由は、すべて実装してあります。

## 決めたこと

1. **置き場所は新しい crate `crates/fraktory-dot`** にします。`no_std` と `alloc` で書き、依存は `fraktory-domain` だけです。DOT はワークフローを書く形式の1つで、ドメインの概念ではないためです。
2. **表にない `shape` は、行番号と理由を付けて拒否します。** 仕様 §4.2 では既定の handler で動きますが、既定の handler で動かす仕組みがまだないので、今は拒否します。読み替えは `req~attractor-handler-registry-resolve~1` を実装するときに決めます。
3. **宣言のない node は足しません。** 読む側は辺をそのまま返し、`Graph::new` が拒否します。
4. **実装は6つの PR に分けます**（[PR の分け方](#pr-の分け方)）。

仕様 §2.13 の3つの例は、今はどれも読めません。引用符のない値（`shape=Mdiamond`）、つないだ辺、`graph [...]`、`rankdir=LR`、`prompt` など、今の範囲で拒否する構文を使っているためです。このうち Human gate の例は、`ship_it` と `fixes` を宣言せずに辺で使っています。辺の行き先があることを求める §7.2 の `edge_target_exists` と合わないので、構文をすべて読めるようになっても、この例からは `Graph` を作れません。

## 読める例

今の範囲で受理する基準の例です。受理のテストに、このまま使います。

```dot
// Release workflow
digraph release {
  start [shape="Mdiamond", label="Start"]
  write_code [
    label="Write \"hello\" // not a comment",
    type="codergen"
  ];
  review [shape="hexagon", label=""]  /* the label falls back to the id */
  done [shape="Msquare"]

  start -> write_code
  write_code -> review;
  review -> done [label="Approve"]
  review -> write_code [label="Fix"]
}
```

結果は、node が3行目の `start`、4行目の `write_code`、8行目の `review`、9行目の `done` の4つ、辺が11〜14行目の4本です。`review` の表示の名前は `review` です。この並びを `Graph::new` に渡すと `Graph` ができます。

## 段階と型

```text
&[u8] ──構文を読む──▶ Vec<Statement> ──build──▶ ParsedGraph ──使う側──▶ Graph / Pipeline
```

| 段 | 決めること | 決めないこと |
| --- | --- | --- |
| 構文を読む | 字句、コメント、エスケープ、文の形、対応しない構文、id の綴り | 属性の名前と値の意味 |
| build | 属性の名前、重複、空文字、`shape` の値、文と同じ順と行 | node の重なり、辺の端の有無 |
| `Graph::new` | node の重なり、辺の端の有無 | 開始、終端、到達性 |

```rust
impl ParsedGraph {
  pub fn parse(source: &[u8]) -> Result<Self, ReadError>;
  pub fn nodes(&self) -> &[ParsedNode]; // node(), line()
  pub fn edges(&self) -> &[ParsedEdge]; // edge(), line()
}
// ReadError: line(), reason() -> &ReadErrorReason

pub(crate) enum Statement {
  Node { line: usize, id: NodeId, attributes: Vec<Attribute> },
  Edge { line: usize, from: NodeId, to: NodeId, attributes: Vec<Attribute> },
}
pub(crate) struct Attribute { line: usize, name: String, value: String }
```

- **`Statement` を分ける理由**: 仕様 §2.2 の文法にある概念です。スコープごとの既定値（§2.10、§2.11）と、つないだ辺の展開（§2.9）は、文の並びの上の規則なので、構文の段と意味の段を分けておきます。使う側に要るのは `ParsedGraph` だけなので、公開しません。
- **`Statement` が `NodeId` だけを解釈済みで持つ理由**: id の綴り（`[A-Za-z_][A-Za-z0-9_]*`）は文法の `Identifier` そのものなので、構文の段で決めます。属性は、文法の `Attr ::= Key '=' Value` のまま、解釈せずに持ちます。
- **入口が `&[u8]` である理由**: UTF-8 でないファイルも、行番号を付けて拒否できるようにするためです。UTF-8 かどうかは文字列の値だけで調べ、コメントの中は調べません。
- `digraph` の後のグラフの名前は、綴りを確かめるだけで、結果には残しません。今は使う側がないためです。

| ファイル | 仕事 |
| --- | --- |
| `parsed_graph.rs`、`parsed_node.rs`、`parsed_edge.rs`、`read_error.rs`、`read_error_reason.rs` | 公開の型 |
| `lexer.rs`、`token.rs` | 空白とコメントを飛ばし、字句を1つ読む。**`"` を見て文字列に入る振り分けは、`lexer.rs` のこの1か所だけ** |
| `string_literal.rs` | 文字列の終わりとエスケープ。値は `Vec<u8>` で返す |
| `parser.rs` | 字句から `Vec<Statement>` を作る。`String::from_utf8` を呼ぶのはここだけ |
| `statement.rs`、`attribute.rs` | 非公開の型 |
| `build.rs` | `Vec<Statement>` から `ParsedGraph` を作る |
| `bytes.rs` | 添字によるバイトの比較 |

`parser.rs` は、属性の `=` の後の空白とコメントを飛ばして、次の1バイトを見ます。使うのは、値が文字列でないときの理由（`UnquotedValue`、`HtmlLabel` など）を決めるためだけです。`"` なら何もせず、`lexer.rs` に字句を読ませます。

## 読めるもの

```text
Graph     ::= 'digraph' Identifier '{' Statement* '}'
Statement ::= (NodeStmt | EdgeStmt) ';'?
NodeStmt  ::= Identifier Attrs?                  属性は label、shape、type
EdgeStmt  ::= Identifier '->' Identifier Attrs?  属性は label
Attrs     ::= '[' Name '=' String (',' Name '=' String)* ']'
```

- 空白は、スペース、タブ、CR、LF です。
- コメントは空白と同じに扱います。`//` から改行かファイルの終わりまでと、`/*` から最初の `*/` までで、入れ子にはしません。`a/**/b` は2つの識別子になり、`-/**/>` は辺の演算子になりません。
- 識別子は `[A-Za-z0-9_]` の最も長い並びを切り出してから、綴りを確かめます。
- 予約語は、小文字の `digraph`、`graph`、`strict`、`subgraph`、`node`、`edge` の6つです。`Node` や `GRAPH` は id に使えます。仕様の文法が小文字の綴りだけを書いているためです。

### 空文字と省略

| 書き方 | 扱い | 根拠 |
| --- | --- | --- |
| node の `label=""` | 書かないのと同じ。表示の名前は id | `req~attractor-dot-node-attributes~1` の補足 |
| 辺の `label=""` | 書かないのと同じ | 仕様 §2.7 の既定値が空文字 |
| `type=""` | 書かないのと同じ。`shape` で決まる | 仕様 §2.6 の既定値が空文字 |
| `shape=""` | `InvalidShape` で拒否 | 既定値は `box` で、空文字を省略とみなす根拠がない |

### 重なる node と宣言のない node

| 入力 | 読んだ結果 | `Graph::new` の誤り |
| --- | --- | --- |
| `a; a` | node が2つ | `DuplicateNode(a)` |
| `a; a -> b` | node が1つ、辺が1本 | `MissingTarget` |
| `b; a -> b` | node が1つ、辺が1本 | `MissingSource` |
| `a -> a` だけ | 辺が1本 | `MissingSource` と `MissingTarget` の2件 |

`GraphError` は行番号を持ちません。使う側は、`DuplicateNode` の id を `ParsedNode` の `node().id()` と、`MissingSource` と `MissingTarget` の辺を `ParsedEdge` の `edge()` と突き合わせ、一致したものの `line()` を示します。等しい辺が2本あれば誤りも2件になり、どちらも渡した順に並びます。

## 拒否するもの

`ReadErrorReason` は理由ごとの値を持ちます。文章だけを持つ `Other` は作りません。

### 対応しない構文

| 入力 | 理由 |
| --- | --- |
| `graph G {` | `UndirectedGraph` |
| `strict` で始まるファイル | `StrictGraph` |
| `}` の後の `digraph`、`graph`、`strict` | `MultipleGraphs` |
| `a -- b` | `UndirectedEdge` |
| 文か辺の端の位置にある `subgraph` と `{` | `Subgraph` |
| `node [`、`edge [` | `DefaultBlock` |
| `graph [`、トップレベルの `key = value` | `GraphAttribute` |
| `a -> b -> c` | `ChainedEdge` |
| `shape=box`、`weight=-1`、`timeout=900s` | `UnquotedValue` |
| `label=<b>` | `HtmlLabel` |
| `prompt="…"`、辺の `shape`、`a.b="…"` | `UnsupportedAttribute { name }` |

### 書き方の誤り

| 入力 | 理由 |
| --- | --- |
| `[label="A" shape="box"]` | `MissingComma` |
| 閉じていない `"` と `/*` | `UnterminatedString`、`UnterminatedComment` |
| `\q`、`\r` など、4つのほかのエスケープ | `InvalidEscape` |
| 文字列の値が UTF-8 でない | `InvalidUtf8` |
| `1abc` を node の id に使う | `InvalidNodeId(ParseNodeIdError)` |
| 同じブロックの同じ名前の属性 | `DuplicateAttribute { name }` |
| `shape="star"`、`shape=""` | `InvalidShape(ParseShapeError)` |
| `@`、単独の `-`、`a:port` の `:`、BOM、文字列の外の非 ASCII | `UnexpectedCharacter` |
| `[]`、`[label="A",]`、`[...] [...]`、`;;`、`{ ; }`、id に使った `"a"`、`digraph {` | `UnexpectedToken` |
| 途中でファイルが終わる | `UnexpectedEnd` |

### 仕様から決まらない境目

| 入力 | 扱い |
| --- | --- |
| 文の位置の `node`、`edge`、`graph`（次が `[` でない。`node }`、`edge;`、`node -> a`） | `ReservedWord` |
| 文の位置の `strict`、`digraph` | `ReservedWord` |
| 辺の端の予約語（`a -> edge`）。`subgraph` だけは `Subgraph` | `ReservedWord` |
| 属性の名前が予約語（`[node="A"]`） | `ReservedWord` |
| `digraph node {` | `ReservedWord` |
| `digraph 1abc {` | `InvalidGraphName`。グラフの名前は node の id ではないので、`InvalidNodeId` は使わない |
| 空のファイル、コメントだけのファイル | `UnexpectedEnd` |
| `Digraph G {`、先頭の `subgraph`、`node`、`edge`、`{` | `UnexpectedToken` |
| `}` の後の `a`、`;`、`{`、`}`、`subgraph` | `UnexpectedToken` |
| `a -> b -- c`、`a -- b -> c` | どちらも `UndirectedEdge`。左から読み、最初に対応できない演算子の理由を返す。`a -> b -> c -- d` は `ChainedEdge` |
| `a ->` の後の `}`、`;`、`[` | `UnexpectedToken` |
| `a ->` の後のファイルの終わり | `UnexpectedEnd` |
| 文字列の中の `\` の直後がファイルの終わり | `UnterminatedString` |
| 文字列の中の `\` の直後が改行 | `InvalidEscape`。DOT の行の継続は読まない |
| 文字列の中の改行（`\` なし） | 受理し、値に残す |
| 複数行の文字列の途中に、UTF-8 でないバイトがある | `InvalidUtf8`。行は、そのバイトの行ではなく、文字列が始まる行 |
| `[label="", label="A"]` | `DuplicateAttribute`。値を見ずに、名前だけで判定する |
| `[a.b="x"]` | `UnsupportedAttribute`。構文の段は名前を `a.b` のまま残し、build がほかの対応しない名前と同じ順で拒否する |
| `[a..b="x"]`、`[.a="x"]`、`[a.="x"]` | `UnexpectedToken`。文法の `QualifiedId` に合わない |
| トップレベルの `a.b = "x"` | `UnexpectedToken`。文法の `GraphAttrDecl` の名前は識別子だけ |
| `/*/` | 閉じていないので `UnterminatedComment` |
| `//` の中の `/*`、`/* */` の中の `//` | コメントの中の文字。何も始めない |
| 単独の `/`、`#` で始まる行 | `UnexpectedCharacter` |
| `[label "A"]`、`[="A"]`、`[label=]` | `UnexpectedToken` |

属性の `=` の後は、次の1バイトで理由を決めます。`"` なら文字列、`<` なら `HtmlLabel`、`]`、`,`、`;`、`}` なら `UnexpectedToken`、ファイルの終わりなら `UnexpectedEnd`、ほかはすべて `UnquotedValue` です。

## 行番号

- 1から数え、`\n` だけで増やします。最後の行は、`\n` の数に1を足したものです。列は持ちません。
- node と辺の行は、文の最初の識別子の行です。
- 誤りの行は、原則として、理由になった字句か文字の行です。`MissingComma` は次の名前の行、`ChainedEdge` は2つ目の `->` の行になります。
- 属性の名前、重複、`shape` の値の誤りは、その属性の名前の行です。
- `UnterminatedString`、`UnterminatedComment`、`InvalidUtf8` は、その文字列かコメントが始まる行です。`InvalidEscape` は `\` の行です。
- `DefaultBlock`、`GraphAttribute`、`Subgraph` は、`node`、`edge`、`graph`、`subgraph`、`{`、`key = value` の `key` の行です。`UnquotedValue` と `HtmlLabel` は、値が始まる行です。
- `UnexpectedEnd` は、属性のブロックの中なら `[` の行、文か `}` を待つ所なら `{` の行、ほか（`digraph G` や `a ->` の後）は最後の行です。

## 返す誤り

返す誤りは1件です。構文の段は、誤りに当たるまでに読めた文と、その誤りを両方返します。読めた文を先に build で調べ、問題がなければ構文の誤りを返します。2行目に `prompt="x"`、5行目に `a -- b` があれば、2行目の誤りが出ます。

1つの文の中の順は、次のとおりです。

1. 構文の誤り。`a [prompt="x" shape="box"]` は `MissingComma` になります。その文はまだ `Statement` になっていないためです。
2. 対応しない名前と、名前の重複。書いた順に見ます。
3. `shape` の値。

このため、複数行のブロックでは行の順と食い違うことがあります。次の例は、2行目の `star` より先に、3行目の `prompt` を返します。

```dot
digraph G { a [
  shape="star",
  prompt="x"
] }
```

## 検証

| 規則 | Quint と MBT | 例のテストと PBT | Lean |
| --- | :-: | :-: | :-: |
| 引用符、エスケープ、コメントの境目 | － | ○ | ○ |
| 文から node と辺を作る規則 | ○ | ○ | ○ |
| コンマ、複数行のブロック、省ける `;`、1つの `digraph`、有向の辺 | － | ○ | － |
| 対応しない構文の拒否、行番号 | － | ○ | － |
| どのバイト列でも panic しない | － | ○ | － |

`parser.rs` は Lean に変換しますが、定理は付けません。字句の並び全体の定理も作りません。

### 参照モデルと定理

`dot.qnt` の入力は `Statement` の並びで、結果は node と辺か、最初の誤りです。文字列は Quint では等しいかどうかしか比べられないので、文字列とコメントの規則は持ちません。対応しない構文は、読めた文の後ろにある行番号だけの値で表します。

`Dot/Build.lean` の定理は、モデルの不変条件と同じ名前にします。ただし、強さは2つに分かれます。`build` は標準ライブラリの `Str.is_empty`、`Str.as_bytes`、`String.as_str`、`String.as_bytes`、`String::from` を呼び、Lean ではこの5件が中身のない宣言になるためです。

| 不変条件 | 意味 | Lean の定理の前提 |
| --- | --- | --- |
| `nodesFollowStatements`、`edgesFollowStatements` | 文と同じ順、同じ数、同じ行、同じ id | 5件が何を返しても成り立つ |
| `repeatedNodesAreKept` | 同じ id の文が2つなら node も2つ | 同上 |
| `undeclaredEndsAreNotAdded` | 辺だけに出る id の node を足さない | 同上 |
| `rejectionHasNoGraph` | 誤りがあれば結果はなく、なければ結果がある | 同上（`Result` の型が保証する） |
| `emptyTextMeansUnwritten` | 空の `label` と `type` は、書かないのと同じ | 5件が同じバイト列を扱い（`StringModel`）、属性の値が `Usize.max` バイトに収まる（`AllStringsFit`） |
| `problemsAreRejected` | 対応しない属性、重複、表にない `shape` があれば拒む | 同上 |
| `firstProblemIsReported` | 誤りの行と理由は、最初の問題のもの | 同上 |

- `problemsAreRejected`、`rejectionHasNoGraph`、`firstProblemIsReported` のうち、`UnsupportedSyntax` の側は定理にしません。構文の誤りは `build` の入力になく、`ParsedGraph::parse` が `build` の後で返すためです。この順は MBT と例のテストで確かめます。
- 下の3つは、5件の振る舞いを前提に置くので、モデルの不変条件より弱い定理です。5件が Rust のとおりに動くことは、MBT とテストで確かめます。
- `StringModel` は、`String::from` が元の文字列を返すことを、`Usize.max` バイトに収まる文字列だけに求めます。Lean の `Str` は `Usize.max` バイトまでしか表せず、`String` には上限がないので、すべての文字列に求めると、成り立たない前提になります。この形の前提を満たす関数があることは、`stringOpsModel_satisfiable` で証明します。
- `AllStringsFit` は実行時の入力を狭めません。Rust の `String` の長さは `isize::MAX` 以下で、`usize::MAX` を超えないためです。
- 上の5つも、定理の文に `build` が出てくるので、依存する公理の一覧には5件が載ります。証明が5件の返す値を使わないことと、一覧に載らないことは別です。
- どの綴りの id と `shape` を受理するかは、`fraktory-domain` の証明とテストに任せます。
- [aeneas-guide.md](../aeneas-guide.md) の規則2（判定の中で `str` と `String` を使わない）の例外にします。`Attribute` をバイト列にすると、ドメインの `parse(&str)` に渡す所で `String` に戻す処理が要り、証明の都合の変換が増えるためです。

文字列とコメントの定理は、次の3つの単位で示します。標準ライブラリの宣言には依存しない見込みです。

1. **文字列を読む関数**: 終わりは、エスケープされていない最初の `"`。値は、4つのエスケープを戻したバイト列。ほかの `\x` と、閉じない入力は拒否する。
2. **空白とコメントを飛ばす関数**: 返す位置までは、空白、行コメント、ブロックコメントの並び。返す位置は、空白でもコメントの始まりでもない。`/*/` は閉じていない。
3. **字句を1つ読む関数**: 空白を飛ばした位置が `"` なら、1の結果を字句にし、その範囲の中では2を呼ばない。

文字列の中の `//` と `/*` がコメントにならないことは、3で示します。1だけでは、`"` より先にコメントとして読む誤りを見つけられません。3つの定理が届くのはバイト列までです。`Attribute` の `String` との間には、中身を示せない `String::from_utf8` が挟まります。

### Aeneas で変換できる書き方

字句解析と `parser.rs` の骨組みを Charon と Aeneas で変換し、`lake build` まで通ることを確かめました。字句解析から届く範囲は、中身のない宣言が0件でした。次の書き方を守ります。

| 項目 | 書き方 |
| --- | --- |
| 行番号の桁あふれ | `saturating_add` で足す。改行は、読む範囲を決めた後に別の関数で数え、文字列とコメントを読む関数には入れない。定理に長さの前提が要らなくなる |
| ループの中の `return` | 1重の `while` か `loop` なら変換できる。入れ子のループの内側からは `return` しない |
| 予約語との比較 | 定数は、ループのない関数で読み、ループのある `bytes::equal` に渡す |
| `String::from_utf8` | `string_literal.rs` は `Vec<u8>` を返し、`parser.rs` の1つの関数だけで `String` にする |
| ローカル変数の名前 | crate の直下のモジュールと同じ名前（`attribute`、`token` など）を付けない。変換は通るが、`lake build` で落ちる |
| 可変参照と借用 | 可変参照を `match` で選ばない。ループの後で、借用を含む `match` の結果を合流させない。属性の位置から値を読む関数に分ける |

最後の項目で分ける関数は、「書かれた label を読む」のように1つの属性を読む仕事を持つものにします。`bool` を返すだけの関数が要るなら、設計を見直します。

`Shape::parse` は `Iterator::find` を使っていて、変換しても `lake build` が通りません。`FidelityMode` などと同じバイトの比較に書き換えます。受理する綴りも誤りも変えません。

### PBT とテスト

- 任意のバイト列と、DOT の字句を多く含む並びの両方で panic しない。
- 任意の文字列を書き出して読むと、元に戻る。
- コメントを、同じ数の改行を持つ1文字以上の空白に置き換えても、行番号を含めて結果が同じ。
- 字句の間に空白、改行、コメント、省ける `;` を足しても、行番号を除いて結果が同じ。
- コンマを1つ抜くと拒否する。
- [拒否するもの](#拒否するもの)の表は、1つずつ行番号と理由を確かめる例のテストにする。
- MBT は、モデルの文の並びを DOT に書き出し、`ParsedGraph::parse` の結果と比べる。

## PR の分け方

| PR | 中身 | push の条件 |
| --- | --- | --- |
| 1 | この文書、`dot.qnt` と登録、要求の `Needs:` の見込みとコメントの要求の文 | なし |
| 先行 | `Shape::parse` の書き換え。`fraktory-domain` だけを変える | なし |
| 2 | crate の配線、字句、文字列、`Statement`、`label` だけの node の文 | PR 3 の証明が手元で通っている |
| 3 | 文字列とコメントの証明 | PR 2 のマージ後 |
| 4 | `shape`、`type`、辺、残りの拒否、MBT | 先行 PR のマージ後で、PR 5 の証明が手元で通っている |
| 5 | build の証明、`lean_audit` の許可リストと負の対照 | PR 4 のマージ後 |
| 6 | 7つの要求の draft を外し、タグを付ける | PR 3 と PR 5 のマージ後 |

- PR 2 と PR 4 の本文には、残っている証明と、それが入る PR を書きます。要求は PR 6 まで draft のままです。
- PR 5 の負の対照では、`Dot/Build` に許した5件を、ほかのモジュールで使うと落ちることも試します。
- 次のどちらかになったら、先へ進まず、Issue を分けるかをオーナーに相談します。
  - 字句解析と `parser.rs` の骨組みを変換できる形にするまでの書き直しが、2回を超える。試しでは1回でした。
  - PR 3 の手書きの行が、900行を超える。
