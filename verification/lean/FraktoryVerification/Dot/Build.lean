import FraktoryVerification.Generated.FraktoryDot
import FraktoryVerification.Attractor.Bytes
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-dot/src/build.rs` の証明

`build` が、`models/attractor/dot.qnt` の不変条件を、どの長さの文の並びでも満たすことを示す。
定理の名前は不変条件の名前と同じにしている。

| 不変条件 | 定理 | 前提 |
| --- | --- | --- |
| `nodesFollowStatements` | `nodesFollowStatements` | なし |
| `edgesFollowStatements` | `edgesFollowStatements` | なし |
| `repeatedNodesAreKept` | `repeatedNodesAreKept` | なし |
| `undeclaredEndsAreNotAdded` | `undeclaredEndsAreNotAdded` | なし |
| `rejectionHasNoGraph` | `rejectionHasNoGraph` | なし |
| `emptyTextMeansUnwritten` | `emptyTextMeansUnwritten` | `StringModel` と `AllStringsFit` |
| `problemsAreRejected` | `problemsAreRejected` | `StringModel` と `AllStringsFit` |
| `firstProblemIsReported` | `firstProblemIsReported` | `StringModel` と `AllStringsFit` |

`String` と `str` の5つの関数は Aeneas で中身のない宣言になる。上の5つの定理は、その5つが何を返しても成り立つ。
下の3つは、その振る舞いを `StringModel` という前提にし、属性の値が `Usize.max` バイトに収まること（`AllStringsFit`）も前提にする。
`StringModel` の形の前提を満たす関数があることは、`stringOpsModel_satisfiable` で示す。

モデルの `given_syntax_line`（文の並びの後ろにある構文の誤り）は `build` の入力にないので、ここでは示さない。
構文の誤りを後から返すのは `ParsedGraph::parse` で、MBT と例のテストで確かめる。

証明の筋: 属性のループと文のループを、残りの並びについての帰納法で1手ずつ読む。読み終えた属性に名前の問題がないことを
不変条件にすると、ループの変数は `find` で書ける。最後に、最初の問題か、文どおりの node と辺のどちらかになる。
-/

namespace fraktory_dot.build

open statement «attribute» read_error read_error_reason parsed_node parsed_edge parsed_graph
open fraktory_dot.fraktory_domain.attractor.node_id (NodeId)
open fraktory_dot.fraktory_domain.attractor.node (Node)
open fraktory_dot.fraktory_domain.attractor.edge (Edge)
open fraktory_dot.fraktory_domain.attractor.shape (Shape)

/-! ## 生成されたループを1手ずつ読むための補題 -/

private theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {y : β} (h : Std.bind x f = ok y) :
    ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k =>
    have hs : Std.bind (Result.vis i k) f ⦃ _ => True ⦄ := by rw [h]; simp
    simp at hs
  | div =>
    have hs : Std.bind Result.div f ⦃ _ => True ⦄ := by rw [h]; simp
    simp at hs

private theorem eq_ok_of_spec {α : Type} {x : Result α} {p : α → Prop} (h : x ⦃ r => p r ⦄) : ∃ a, x = ok a ∧ p a := by
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

private theorem loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, h]; simp

private theorem loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x x' : α}
    (h : body x = ok (.cont x')) : loop body x = loop body x' := by
  rw [loop, h]; simp

private theorem loop_ok {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β}
    (h : loop body x = ok y) :
    body x = ok (.done y) ∨ ∃ x', body x = ok (.cont x') ∧ loop body x' = ok y := by
  rw [loop] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok h
  cases r with
  | cont x' => exact .inr ⟨x', hr, h⟩
  | done z => exact .inl (by rw [hr]; simpa using h)

private theorem next_nil {T : Type} (iter : alloc.vec.into_iter.IntoIter T) (h : iter.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all

private theorem next_cons {T : Type} (iter : alloc.vec.into_iter.IntoIter T) (a : T) (rest : List T)
    (h : iter.val = a :: rest) :
    ∃ iter', alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some a, iter') ∧ iter'.val = rest := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · simp_all
  · rename_i hd tl heq
    rw [h] at heq
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact ⟨_, rfl, by simp⟩

private theorem push_ok {T : Type} {v v' : alloc.vec.Vec T} {a : T} (h : alloc.vec.Vec.push v a = ok v') :
    v'.val = v.val ++ [a] := by
  have hs : alloc.vec.Vec.push v a ⦃ r => r = v' ⦄ := by rw [h]; simp
  unfold alloc.vec.Vec.push at hs
  dsimp only at hs
  split at hs
  · simp only [WP.spec_ok] at hs
    simp [← hs]
  · simp at hs

private theorem push_fits {T : Type} (v : alloc.vec.Vec T) (a : T) (h : v.val.length + 1 ≤ Usize.max) :
    ∃ v', alloc.vec.Vec.push v a = ok v' ∧ v'.val = v.val ++ [a] := by
  unfold alloc.vec.Vec.push
  dsimp only
  split
  · exact ⟨_, rfl, by simp⟩
  · rename_i hn
    simp [h] at hn

/-! ## 文と、読んだ node と辺の対応 -/

/-- 文の並びを読んだ node と辺。文を1つずつ `node` と `edge` で読み、文の行を付ける。 -/
inductive ReadAs : List Statement → List ParsedNode → List ParsedEdge → Prop
  | nil : ReadAs [] [] []
  | node {line : Std.Usize} {id : NodeId} {attributes : alloc.vec.Vec Attribute} {n : Node}
      {rest : List Statement} {nodes : List ParsedNode} {edges : List ParsedEdge}
      (hread : build.node id attributes = ok (.Ok n)) (hrest : ReadAs rest nodes edges) :
      ReadAs (.Node line id attributes :: rest) (⟨n, line⟩ :: nodes) edges
  | edge {line : Std.Usize} {source target : NodeId} {attributes : alloc.vec.Vec Attribute} {e : Edge}
      {rest : List Statement} {nodes : List ParsedNode} {edges : List ParsedEdge}
      (hread : build.edge source target attributes = ok (.Ok e)) (hrest : ReadAs rest nodes edges) :
      ReadAs (.Edge line source target attributes :: rest) nodes (⟨e, line⟩ :: edges)

private theorem body_node {iter iter' : alloc.vec.into_iter.IntoIter Statement} {line : Std.Usize} {id : NodeId}
    {attributes : alloc.vec.Vec Attribute} (nodes : alloc.vec.Vec ParsedNode) (edges : alloc.vec.Vec ParsedEdge)
    (h : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (.Node line id attributes), iter')) :
    build_loop.body iter nodes edges = Std.bind (build.node id attributes) fun r => match r with
      | .Ok n => Std.bind (alloc.vec.Vec.push nodes ⟨n, line⟩) fun pushed => ok (.cont (iter', pushed, edges))
      | .Err e => ok (.done (.Err e)) := by
  unfold build_loop.body
  rw [h]
  simp only [bind_ok, ParsedNode.new]
  rfl

private theorem body_edge {iter iter' : alloc.vec.into_iter.IntoIter Statement} {line : Std.Usize}
    {source target : NodeId} {attributes : alloc.vec.Vec Attribute} (nodes : alloc.vec.Vec ParsedNode)
    (edges : alloc.vec.Vec ParsedEdge)
    (h : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some (.Edge line source target attributes), iter')) :
    build_loop.body iter nodes edges = Std.bind (build.edge source target attributes) fun r => match r with
      | .Ok e => Std.bind (alloc.vec.Vec.push edges ⟨e, line⟩) fun pushed => ok (.cont (iter', nodes, pushed))
      | .Err e => ok (.done (.Err e)) := by
  unfold build_loop.body
  rw [h]
  simp only [bind_ok, ParsedEdge.new]
  rfl

private theorem build_loop_reads (rest : List Statement) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Statement) (nodes : alloc.vec.Vec ParsedNode)
      (edges : alloc.vec.Vec ParsedEdge) (graph : ParsedGraph), iter.val = rest →
      build_loop iter nodes edges = ok (.Ok graph) →
      ∃ ns es, graph.nodes.val = nodes.val ++ ns ∧ graph.edges.val = edges.val ++ es ∧ ReadAs rest ns es := by
  induction rest with
  | nil =>
    intro iter nodes edges graph hiter h
    have hbody : build_loop.body iter nodes edges = ok (.done (.Ok ⟨nodes, edges⟩)) := by
      simp [build_loop.body, next_nil iter hiter, ParsedGraph.new]
    unfold build_loop at h
    rw [loop_done hbody] at h
    have hg : (⟨nodes, edges⟩ : ParsedGraph) = graph := by simpa using h
    subst hg
    exact ⟨[], [], by simp, by simp, .nil⟩
  | cons s rest ih =>
    intro iter nodes edges graph hiter h
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter s rest hiter
    unfold build_loop at h
    cases s with
    | Node line id attributes =>
      have hbody := body_node nodes edges hnext
      rcases loop_ok h with hstep | ⟨x', hstep, hrest⟩ <;> dsimp only at hstep <;> rw [hbody] at hstep <;>
        obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep <;> rcases r with n | e <;> dsimp only at hstep
      · obtain ⟨pushed, hp, hstep⟩ := bind_eq_ok hstep
        simp at hstep
      · simp at hstep
      · obtain ⟨pushed, hp, hstep⟩ := bind_eq_ok hstep
        have hx : (iter', pushed, edges) = x' := by simpa using hstep
        subst hx
        obtain ⟨ns, es, h1, h2, h3⟩ := ih iter' pushed edges graph hiter' hrest
        refine ⟨⟨n, line⟩ :: ns, es, ?_, h2, .node hr h3⟩
        simp [h1, push_ok hp]
      · simp at hstep
    | Edge line source target attributes =>
      have hbody := body_edge nodes edges hnext
      rcases loop_ok h with hstep | ⟨x', hstep, hrest⟩ <;> dsimp only at hstep <;> rw [hbody] at hstep <;>
        obtain ⟨r, hr, hstep⟩ := bind_eq_ok hstep <;> rcases r with n | e <;> dsimp only at hstep
      · obtain ⟨pushed, hp, hstep⟩ := bind_eq_ok hstep
        simp at hstep
      · simp at hstep
      · obtain ⟨pushed, hp, hstep⟩ := bind_eq_ok hstep
        have hx : (iter', nodes, pushed) = x' := by simpa using hstep
        subst hx
        obtain ⟨ns, es, h1, h2, h3⟩ := ih iter' nodes pushed graph hiter' hrest
        refine ⟨ns, ⟨n, line⟩ :: es, h1, ?_, .edge hr h3⟩
        simp [h2, push_ok hp]
      · simp at hstep

private theorem build_eq (statements : alloc.vec.Vec Statement) :
    build statements = build_loop statements (alloc.vec.Vec.new ParsedNode) (alloc.vec.Vec.new ParsedEdge) := by
  unfold build alloc.vec.IntoIteratorVec.into_iter
  exact bind_ok _ _

/-- `build` が読めたら、結果は文を1つずつ読んだものになる。 -/
private theorem build_reads {statements : alloc.vec.Vec Statement} {graph : ParsedGraph}
    (h : build statements = ok (.Ok graph)) : ReadAs statements.val graph.nodes.val graph.edges.val := by
  rw [build_eq] at h
  obtain ⟨ns, es, h1, h2, h3⟩ := build_loop_reads _ _ _ _ _ rfl h
  simp at h1 h2
  rw [h1, h2]
  exact h3

/-! ## 属性の規則 -/

/-- `label`。 -/
def labelName : List Std.U8 := [108#u8, 97#u8, 98#u8, 101#u8, 108#u8]
/-- `shape`。 -/
def shapeName : List Std.U8 := [115#u8, 104#u8, 97#u8, 112#u8, 101#u8]
/-- `type`。 -/
def typeName : List Std.U8 := [116#u8, 121#u8, 112#u8, 101#u8]

/-- 文字列の5つの関数の振る舞い。`text s` は `s` の `&str`、`utf8 s` は `s` のバイト列。

`Str` は `Usize.max` バイトまでしか表せず、Lean の `String` には上限がない。`from_str` をすべての `String` に求めると、
どの関数でも満たせない前提になるので、`Usize.max` バイトに収まる文字列に限る。 -/
structure StringOpsModel (asBytes : String → Result (Slice Std.U8)) (asStr : String → Result Str)
    (strAsBytes : Str → Result (Slice Std.U8)) (strIsEmpty : Str → Result Bool) (fromStr : Str → Result String)
    (text : String → Str) (utf8 : String → Slice Std.U8) : Prop where
  as_bytes : ∀ s, asBytes s = ok (utf8 s)
  as_str : ∀ s, asStr s = ok (text s)
  str_as_bytes : ∀ s, strAsBytes (text s) = ok (utf8 s)
  str_is_empty : ∀ s, strIsEmpty (text s) = ok (decide ((utf8 s).val = []))
  from_str : ∀ s, s.utf8ByteSize ≤ Usize.max → fromStr (text s) = ok s

/-- 標準ライブラリの5つの関数が、`StringOpsModel` のとおりに振る舞う。 -/
abbrev StringModel (text : String → Str) (utf8 : String → Slice Std.U8) : Prop :=
  StringOpsModel alloc.string.String.as_bytes alloc.string.String.as_str core.str.Str.as_bytes core.str.Str.is_empty
    alloc.string.String.Insts.CoreConvertFromShared0Str.from text utf8

/-! ### 前提を満たす関数の例 -/

/-- `s` の UTF-8 のバイト列。 -/
private def encode (s : String) : List Std.U8 := s.toUTF8.data.toList.map fun b => ⟨b.toBitVec⟩

/-- UTF-8 のバイト列を読んだ文字列。UTF-8 でなければ空。 -/
private def decode (bytes : List Std.U8) : String :=
  (String.fromUTF8? ⟨(bytes.map fun b => UInt8.ofBitVec b.bv).toArray⟩).getD ""

/-- `s` の `&str`。`Usize.max` バイトに収まらなければ空。 -/
private def encodeStr (s : String) : Slice Std.U8 :=
  if h : (encode s).length ≤ Usize.max then Slice.from (encode s) h else Slice.from [] (by simp)

private theorem encode_length (s : String) : (encode s).length = s.utf8ByteSize := by
  simp [encode]

private theorem decode_encode (s : String) : decode (encode s) = s := by
  have hbytes : (⟨((encode s).map fun b => UInt8.ofBitVec b.bv).toArray⟩ : ByteArray) = s.toByteArray := by
    simp [encode, Function.comp_def]
  unfold decode
  rw [hbytes]
  simp [String.fromUTF8?, s.isValidUTF8]

/-- `StringOpsModel` を満たす関数がある。UTF-8 への変換と、その逆の変換で作る。 -/
theorem stringOpsModel_satisfiable : ∃ asBytes asStr strAsBytes strIsEmpty fromStr text utf8,
    StringOpsModel asBytes asStr strAsBytes strIsEmpty fromStr text utf8 := by
  refine ⟨fun s => ok (encodeStr s), fun s => ok (encodeStr s), fun t => ok t,
    fun t => ok (decide (Slice.val t = [])), fun t => ok (decode (Slice.val t)), encodeStr, encodeStr,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun s h => ?_⟩
  have hfit : (encode s).length ≤ Usize.max := by rwa [encode_length]
  simp [encodeStr, hfit, decode_encode]

/-! ### 名前と値の問題 -/

private theorem equal_eq (left right : Slice Std.U8) :
    bytes.equal left right = ok (decide (left.val = right.val)) := by
  have h : bytes.equal left right ⦃ r => r = true ↔ left.val = right.val ⦄ :=
    _root_.fraktory_domain.attractor.bytes.equal_spec left right
  obtain ⟨b, hb, hiff⟩ := eq_ok_of_spec h
  rw [hb]
  cases b <;> simp_all

/-- `key` という名前の、最初の属性。 -/
def find (utf8 : String → Slice Std.U8) (key : List Std.U8) (attributes : List Attribute) : Option Attribute :=
  attributes.find? fun a => decide ((utf8 a.name).val = key)

/-- `key` という名前の属性に書いた、空でない値。 -/
def written (utf8 : String → Slice Std.U8) (key : List Std.U8) (attributes : List Attribute) : Option String :=
  (find utf8 key attributes).bind fun a => if (utf8 a.value).val = [] then none else some a.value

/-- 前に `before` が書かれた属性 `a` の名前に、問題がある。対応しない名前か、`before` にもある名前。 -/
def HasBadName (utf8 : String → Slice Std.U8) (names : List (List Std.U8)) (before : List Attribute) (a : Attribute) :
    Prop :=
  (utf8 a.name).val ∉ names ∨ ∃ b ∈ before, (utf8 b.name).val = (utf8 a.name).val

/-- 属性 `a` は `shape` で、その値は形の表にない。 -/
def HasBadShape (utf8 : String → Slice Std.U8) (a : Attribute) : Prop :=
  (utf8 a.name).val = shapeName ∧ ∃ error, Shape.parse_bytes (utf8 a.value) = ok (.Err error)

/-- どの属性の名前にも、問題がない。 -/
def NamesAreGood (utf8 : String → Slice Std.U8) (names : List (List Std.U8)) (attributes : List Attribute) : Prop :=
  ∀ before a after, attributes = before ++ a :: after → ¬ HasBadName utf8 names before a

/-- 問題のある属性がある。 -/
def IsBad (utf8 : String → Slice Std.U8) (names : List (List Std.U8)) (attributes : List Attribute) : Prop :=
  ∃ before a after, attributes = before ++ a :: after ∧ (HasBadName utf8 names before a ∨ HasBadShape utf8 a)

/-- `error` は、属性の並びの最初の問題を指す。名前の問題を先に、形の値を後に見る。 -/
def IsFirstProblem (utf8 : String → Slice Std.U8) (names : List (List Std.U8)) (attributes : List Attribute)
    (error : ReadError) : Prop :=
  ∃ before a after, attributes = before ++ a :: after ∧ error.line = a.line ∧
    match error.reason with
    | .UnsupportedAttribute written =>
      written = a.name ∧ (utf8 a.name).val ∉ names ∧ NamesAreGood utf8 names before
    | .DuplicateAttribute written =>
      written = a.name ∧ (∃ b ∈ before, (utf8 b.name).val = (utf8 a.name).val) ∧ NamesAreGood utf8 names before
    | .InvalidShape reason =>
      (utf8 a.name).val = shapeName ∧ Shape.parse_bytes (utf8 a.value) = ok (.Err reason) ∧
        NamesAreGood utf8 names attributes
    | _ => False

/-! ## 属性の並びの補題 -/

private theorem namesAreGood_nil (utf8 : String → Slice Std.U8) (names : List (List Std.U8)) :
    NamesAreGood utf8 names [] := by
  intro before a after h
  simp at h

private theorem namesAreGood_snoc {utf8 : String → Slice Std.U8} {names : List (List Std.U8)}
    {before : List Attribute} {a : Attribute} (h : NamesAreGood utf8 names before)
    (ha : ¬ HasBadName utf8 names before a) : NamesAreGood utf8 names (before ++ [a]) := by
  intro b x c heq
  rcases List.eq_nil_or_concat c with rfl | ⟨c', y, rfl⟩
  · obtain ⟨rfl, hx⟩ := List.append_inj' heq rfl
    obtain rfl : a = x := by simpa using hx
    exact ha
  · have heq' : before ++ [a] = (b ++ x :: c') ++ [y] := by simpa using heq
    exact h b x c' (List.append_inj' heq' rfl).1

private theorem find_eq_none {utf8 : String → Slice Std.U8} {key : List Std.U8} {attributes : List Attribute}
    (h : find utf8 key attributes = none) : ∀ b ∈ attributes, (utf8 b.name).val ≠ key := by
  simpa [find] using h

private theorem find_eq_some {utf8 : String → Slice Std.U8} {key : List Std.U8} {attributes : List Attribute}
    {a : Attribute} (h : find utf8 key attributes = some a) :
    (utf8 a.name).val = key ∧ ∃ before after, attributes = before ++ a :: after := by
  obtain ⟨hp, before, after, heq, -⟩ := List.find?_eq_some_iff_append.mp h
  exact ⟨by simpa using hp, before, after, heq⟩

private theorem find_snoc_same {utf8 : String → Slice Std.U8} {key : List Std.U8} {before : List Attribute}
    {a : Attribute} (hnone : find utf8 key before = none) (ha : (utf8 a.name).val = key) :
    find utf8 key (before ++ [a]) = some a := by
  unfold find at *
  simp [List.find?_append, hnone, ha]

private theorem find_snoc_other {utf8 : String → Slice Std.U8} {key : List Std.U8} (before : List Attribute)
    {a : Attribute} (ha : (utf8 a.name).val ≠ key) :
    find utf8 key (before ++ [a]) = find utf8 key before := by
  unfold find
  simp [List.find?_append, ha]

/-- 名前に問題がなければ、`shape` の値の問題は、最初に見つかる `shape` のものだけ。 -/
private theorem not_isBad {utf8 : String → Slice Std.U8} {names : List (List Std.U8)} {attributes : List Attribute}
    (hgood : NamesAreGood utf8 names attributes)
    (hshape : ∀ a, find utf8 shapeName attributes = some a → ∃ s, Shape.parse_bytes (utf8 a.value) = ok (.Ok s)) :
    ¬ IsBad utf8 names attributes := by
  rintro ⟨before, a, after, heq, hname | ⟨hname, error, herror⟩⟩
  · exact hgood before a after heq hname
  · have hnone : find utf8 shapeName before = none := by
      cases hf : find utf8 shapeName before with
      | none => rfl
      | some b =>
        obtain ⟨hb, b1, b2, hsplit⟩ := find_eq_some hf
        exact absurd (.inr ⟨b, by simp [hsplit], hb.trans hname.symm⟩) (hgood before a after heq)
    have hfind : find utf8 shapeName attributes = some a := by
      unfold find at *
      simp [heq, List.find?_append, hnone, hname]
    obtain ⟨s, hs⟩ := hshape a hfind
    rw [hs] at herror
    simp at herror

/-! ## 属性の値を読む関数 -/

/-- どの属性の値も、`Usize.max` バイトに収まる。 -/
def ValuesFit (attributes : List Attribute) : Prop := ∀ a ∈ attributes, a.value.utf8ByteSize ≤ Usize.max

private theorem ValuesFit.find {utf8 : String → Slice Std.U8} {key : List Std.U8} {attributes : List Attribute}
    {a : Attribute} (hfit : ValuesFit attributes) (h : find utf8 key attributes = some a) :
    a.value.utf8ByteSize ≤ Usize.max :=
  hfit a (List.mem_of_find?_eq_some h)

private theorem node_label_eq {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8) (key : List Std.U8)
    {attributes : List Attribute} (hfit : ValuesFit attributes) :
    node_label ((find utf8 key attributes).map (·.value)) = ok (written utf8 key attributes) := by
  unfold node_label written fraktory_domain.attractor.label.node_label.NodeLabel.parse
  cases hf : find utf8 key attributes with
  | none => simp
  | some a =>
    by_cases h : (utf8 a.value).val = [] <;> simp [m.as_str, m.str_is_empty, m.from_str _ (hfit.find hf), h]

private theorem edge_label_eq {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8) (key : List Std.U8)
    {attributes : List Attribute} (hfit : ValuesFit attributes) :
    edge_label ((find utf8 key attributes).map (·.value)) = ok (written utf8 key attributes) := by
  unfold edge_label written fraktory_domain.attractor.label.edge_label.EdgeLabel.parse
  cases hf : find utf8 key attributes with
  | none => simp
  | some a =>
    by_cases h : (utf8 a.value).val = [] <;> simp [m.as_str, m.str_is_empty, m.from_str _ (hfit.find hf), h]

private theorem domain_equal_eq (left right : Slice Std.U8) :
    fraktory_dot.fraktory_domain.attractor.bytes.equal left right = ok (decide (left.val = right.val)) :=
  equal_eq left right

private theorem shape_total (value : Slice Std.U8) : ∃ r, Shape.parse_bytes value = ok r := by
  unfold Shape.parse_bytes
  simp only [core.slice.Slice.is_empty, domain_equal_eq, bind_ok]
  repeat' (first | exact ⟨_, rfl⟩ | split)

private theorem built_in_total (value : Slice Std.U8) :
    ∃ r, fraktory_domain.attractor.handler.built_in_handler_type.BuiltInHandlerType.parse_bytes value = ok r ∧
      (r = .Err .Empty ↔ value.val = []) := by
  by_cases h : value.val = []
  · refine ⟨.Err .Empty, ?_, by simp [h]⟩
    unfold fraktory_domain.attractor.handler.built_in_handler_type.BuiltInHandlerType.parse_bytes
    simp [core.slice.Slice.is_empty, h]
  · have hne : value.length ≠ 0 := by simpa [Slice.length] using h
    unfold fraktory_domain.attractor.handler.built_in_handler_type.BuiltInHandlerType.parse_bytes
    simp only [core.slice.Slice.is_empty, domain_equal_eq, bind_ok, hne, decide_false, h, iff_false,
      Bool.false_eq_true, ite_false]
    repeat' (first | exact ⟨_, rfl, by simp⟩ | split)

/-- `type` に書いた値 `value` を読んだ handler。組み込みの名前ならその handler、ほかの空でない値なら、その値の独自の handler。 -/
def IsHandlerOf (utf8 : String → Slice Std.U8) (value : String)
    (handler : fraktory_domain.attractor.handler.handler_type.HandlerType) : Prop :=
  match handler with
  | .BuiltIn built_in =>
    fraktory_domain.attractor.handler.built_in_handler_type.BuiltInHandlerType.parse_bytes (utf8 value) = ok (.Ok built_in)
  | .Custom custom =>
    custom = value ∧
      fraktory_domain.attractor.handler.built_in_handler_type.BuiltInHandlerType.parse_bytes (utf8 value) =
        ok (.Err .UnlistedName)

private theorem node_handler_type_eq {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8) (key : List Std.U8)
    {attributes : List Attribute} (hfit : ValuesFit attributes) :
    ∃ r, node_handler_type ((find utf8 key attributes).map (·.value)) = ok r ∧
      match written utf8 key attributes with
      | some value => ∃ handler, r = some handler ∧ IsHandlerOf utf8 value handler
      | none => r = none := by
  unfold node_handler_type written
  cases hf : find utf8 key attributes with
  | none => simp
  | some a =>
    obtain ⟨r, hr, hempty⟩ := built_in_total (utf8 a.value)
    simp only [Option.map_some, m.as_str, bind_ok, fraktory_domain.attractor.handler.handler_type.HandlerType.parse,
      fraktory_domain.attractor.handler.handler_type.HandlerType.classify_bytes,
      fraktory_domain.attractor.handler.custom_handler_type.CustomHandlerType.parse,
      fraktory_domain.attractor.handler.custom_handler_type.CustomHandlerType.check_bytes, m.str_as_bytes, hr,
      Option.bind_some]
    rcases r with built_in | (_ | _)
    · have hne : ¬ (utf8 a.value).val = [] := fun h => by simp [h] at hempty
      simp [hne, core.result.Result.Insts.CoreOpsTry.branch, IsHandlerOf, hr]
    · have he : (utf8 a.value).val = [] := by simpa using hempty
      simp [he, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · have hne : ¬ (utf8 a.value).val = [] := fun h => by simp [h] at hempty
      simp [hne, core.result.Result.Insts.CoreOpsTry.branch, IsHandlerOf, hr, m.from_str _ (hfit.find hf)]

/-- 書いた `shape` の値の形。書いていなければ `Box`。 -/
def IsShapeOf (utf8 : String → Slice Std.U8) (attributes : List Attribute) (shape : Shape) : Prop :=
  match find utf8 shapeName attributes with
  | some a => Shape.parse_bytes (utf8 a.value) = ok (.Ok shape)
  | none => shape = .Box

/-- node は、書いた値をそのまま持つ。空の `label` と `type` は、書かないのと同じ。 -/
structure KeepsText (utf8 : String → Slice Std.U8) (attributes : List Attribute) (n : Node) : Prop where
  label : n.label = written utf8 labelName attributes
  shape : IsShapeOf utf8 attributes n.shape
  handler : match written utf8 typeName attributes with
    | some value => IsHandlerOf utf8 value n.handler
    | none => ∃ built_in, Shape.handler_type n.shape = ok built_in ∧ n.handler = .BuiltIn built_in

private theorem node_new_keeps {utf8 : String → Slice Std.U8} {attributes : List Attribute} {id : NodeId}
    {shape : Option Shape} {handler_type : Option fraktory_domain.attractor.handler.handler_type.HandlerType}
    (hshape : IsShapeOf utf8 attributes (shape.getD .Box))
    (hhandler : match written utf8 typeName attributes with
      | some value => ∃ handler, handler_type = some handler ∧ IsHandlerOf utf8 value handler
      | none => handler_type = none) :
    ∃ n, Node.new id (written utf8 labelName attributes) shape handler_type = ok n ∧ n.id = id ∧
      KeepsText utf8 attributes n := by
  have hbuilt : ∀ s : Shape, ∃ b, Shape.handler_type s = ok b := by
    intro s
    cases s <;> exact ⟨_, rfl⟩
  have hnew : ∃ n, Node.new id (written utf8 labelName attributes) shape handler_type = ok n ∧ n.id = id ∧
      n.label = written utf8 labelName attributes ∧ n.shape = shape.getD .Box ∧
      match handler_type with
      | some handler => n.handler = handler
      | none => ∃ built_in, Shape.handler_type n.shape = ok built_in ∧ n.handler = .BuiltIn built_in := by
    obtain ⟨b, hb⟩ := hbuilt (shape.getD .Box)
    unfold Node.new fraktory_domain.attractor.handler.handler_type.HandlerType.resolve
    cases shape <;> cases handler_type <;> simp_all [lift, core.option.Option.unwrap_or]
  obtain ⟨n, hn, hid, hlabel, hs, hh⟩ := hnew
  refine ⟨n, hn, hid, hlabel, by rw [hs]; exact hshape, ?_⟩
  cases hw : written utf8 typeName attributes with
  | none =>
    simp only [hw] at hhandler
    subst hhandler
    exact hh
  | some value =>
    simp only [hw] at hhandler
    obtain ⟨handler, rfl, hof⟩ := hhandler
    simpa [hh] using hof

/-! ## 属性のループ -/

/-- node に書ける属性の名前。 -/
def nodeNames : List (List Std.U8) := [labelName, shapeName, typeName]
/-- 辺に書ける属性の名前。 -/
def edgeNames : List (List Std.U8) := [labelName]

private theorem node_attribute_eq (value : Slice Std.U8) :
    node_attribute value = ok (if value.val = labelName then some .Label else if value.val = shapeName then some .Shape
      else if value.val = typeName then some .Type else none) := by
  unfold node_attribute
  simp only [lift, equal_eq, bind_ok, labelName, shapeName, typeName, Array.to_slice, Array.make]
  simp only [decide_eq_true_eq]
  split <;> [skip; split <;> [skip; split]] <;> simp_all

private theorem find_isSome {utf8 : String → Slice Std.U8} {key : List Std.U8} {before : List Attribute}
    (h : (find utf8 key before).isSome) : ∃ b ∈ before, (utf8 b.name).val = key := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨hname, x, y, hsplit⟩ := find_eq_some hb
  exact ⟨b, by simp [hsplit], hname⟩

private theorem node_loop_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (id : NodeId) (rest : List Attribute) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Attribute) (before : List Attribute), iter.val = rest →
      ValuesFit (before ++ rest) → NamesAreGood utf8 nodeNames before →
      let r := node_loop iter id ((find utf8 labelName before).map (·.value)) (find utf8 shapeName before)
        ((find utf8 typeName before).map (·.value))
      (∃ error, r = ok (.Err error) ∧ IsFirstProblem utf8 nodeNames (before ++ rest) error) ∨
        ∃ n, r = ok (.Ok n) ∧ ¬ IsBad utf8 nodeNames (before ++ rest) ∧ n.id = id ∧
          KeepsText utf8 (before ++ rest) n := by
  induction rest with
  | nil =>
    intro iter before hiter hfit hgood r
    have hr : r = loop (fun x => node_loop.body id x.1 x.2.1 x.2.2.1 x.2.2.2) (iter, _, _, _) := rfl
    simp only [List.append_nil] at hfit ⊢
    obtain ⟨handler_type, hh, hhandler⟩ := node_handler_type_eq m typeName hfit
    cases hs : find utf8 shapeName before with
    | none =>
      obtain ⟨n, hn, hid, hkeep⟩ := node_new_keeps (id := id) (shape := none) (by simp [IsShapeOf, hs]) hhandler
      refine .inr ⟨n, ?_, not_isBad hgood (by simp [hs]), hid, hkeep⟩
      rw [hr, hs]
      apply loop_done
      simp [node_loop.body, next_nil iter hiter, node_shape, node_label_eq m _ hfit, hh, hn]
    | some a =>
      obtain ⟨hname, x, y, hsplit⟩ := find_eq_some hs
      obtain ⟨shape, hshape⟩ := shape_total (utf8 a.value)
      cases shape with
      | Ok shape =>
        obtain ⟨n, hn, hid, hkeep⟩ :=
          node_new_keeps (id := id) (shape := some shape) (by simp [IsShapeOf, hs, hshape]) hhandler
        refine .inr ⟨n, ?_, not_isBad hgood (by simp [hs, hshape]), hid, hkeep⟩
        rw [hr, hs]
        apply loop_done
        simp [node_loop.body, next_nil iter hiter, node_shape, node_label_eq m _ hfit, hh, hn, m.as_str, Shape.parse,
          m.str_as_bytes, hshape]
      | Err reason =>
        refine .inl ⟨⟨a.line, .InvalidShape reason⟩, ?_, x, a, y, hsplit, rfl, hname, hshape, hgood⟩
        rw [hr, hs]
        apply loop_done
        simp [node_loop.body, next_nil iter hiter, node_shape, m.as_str, Shape.parse, m.str_as_bytes, hshape,
          ReadError.new]
  | cons a rest ih =>
    intro iter before hiter hfit hgood r
    have hr : r = loop (fun x => node_loop.body id x.1 x.2.1 x.2.2.1 x.2.2.2) (iter, _, _, _) := rfl
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter a rest hiter
    have hattr := node_attribute_eq (utf8 a.name)
    have hls : labelName ≠ shapeName := by decide
    have hlt : labelName ≠ typeName := by decide
    have hst : shapeName ≠ typeName := by decide
    have happ : before ++ a :: rest = (before ++ [a]) ++ rest := by simp
    by_cases hl : (utf8 a.name).val = labelName
    · have hattr' : node_attribute (utf8 a.name) = ok (some .Label) := by rw [hattr]; simp [hl]
      have hmem : (utf8 a.name).val ∈ nodeNames := by simp [hl, nodeNames]
      cases hf : find utf8 labelName before with
      | some b =>
        obtain ⟨b, hb, hbname⟩ := find_isSome (by simp [hf] : (find utf8 labelName before).isSome)
        refine .inl ⟨⟨a.line, .DuplicateAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
          ⟨b, hb, hbname.trans hl.symm⟩, hgood⟩
        rw [hr, hf]
        apply loop_done
        simp [node_loop.body, hnext, m.as_bytes, hattr', duplicate, ReadError.new]
      | none =>
        have hgood' := namesAreGood_snoc hgood (a := a) (by
          rintro (h | ⟨b, hb, hbname⟩)
          · exact h hmem
          · exact find_eq_none hf b hb (hbname.trans hl))
        have hstep := ih iter' (before ++ [a]) hiter' (happ ▸ hfit) hgood'
        rw [find_snoc_same hf hl, find_snoc_other before (by rw [hl]; exact hls),
          find_snoc_other before (by rw [hl]; exact hlt), ← happ] at hstep
        have hcont : r = node_loop iter' id (some a.value) (find utf8 shapeName before) ((find utf8 typeName before).map (·.value)) := by
          rw [hr, hf]
          apply loop_cont
          simp [node_loop.body, hnext, m.as_bytes, hattr']
        rw [hcont]
        exact hstep
    by_cases hs : (utf8 a.name).val = shapeName
    · have hattr' : node_attribute (utf8 a.name) = ok (some .Shape) := by rw [hattr]; simp [hs, hls.symm]
      have hmem : (utf8 a.name).val ∈ nodeNames := by simp [hs, nodeNames]
      cases hf : find utf8 shapeName before with
      | some b =>
        obtain ⟨b, hb, hbname⟩ := find_isSome (by simp [hf] : (find utf8 shapeName before).isSome)
        refine .inl ⟨⟨a.line, .DuplicateAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
          ⟨b, hb, hbname.trans hs.symm⟩, hgood⟩
        rw [hr, hf]
        apply loop_done
        simp [node_loop.body, hnext, m.as_bytes, hattr', duplicate, ReadError.new]
      | none =>
        have hgood' := namesAreGood_snoc hgood (a := a) (by
          rintro (h | ⟨b, hb, hbname⟩)
          · exact h hmem
          · exact find_eq_none hf b hb (hbname.trans hs))
        have hstep := ih iter' (before ++ [a]) hiter' (happ ▸ hfit) hgood'
        rw [find_snoc_same hf hs, find_snoc_other before (by rw [hs]; exact hls.symm),
          find_snoc_other before (by rw [hs]; exact hst), ← happ] at hstep
        have hcont : r = node_loop iter' id ((find utf8 labelName before).map (·.value)) (some a) ((find utf8 typeName before).map (·.value)) := by
          rw [hr, hf]
          apply loop_cont
          simp [node_loop.body, hnext, m.as_bytes, hattr']
        rw [hcont]
        exact hstep
    by_cases ht : (utf8 a.name).val = typeName
    · have hattr' : node_attribute (utf8 a.name) = ok (some .Type) := by rw [hattr]; simp [ht, hlt.symm, hst.symm]
      have hmem : (utf8 a.name).val ∈ nodeNames := by simp [ht, nodeNames]
      cases hf : find utf8 typeName before with
      | some b =>
        obtain ⟨b, hb, hbname⟩ := find_isSome (by simp [hf] : (find utf8 typeName before).isSome)
        refine .inl ⟨⟨a.line, .DuplicateAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
          ⟨b, hb, hbname.trans ht.symm⟩, hgood⟩
        rw [hr, hf]
        apply loop_done
        simp [node_loop.body, hnext, m.as_bytes, hattr', duplicate, ReadError.new]
      | none =>
        have hgood' := namesAreGood_snoc hgood (a := a) (by
          rintro (h | ⟨b, hb, hbname⟩)
          · exact h hmem
          · exact find_eq_none hf b hb (hbname.trans ht))
        have hstep := ih iter' (before ++ [a]) hiter' (happ ▸ hfit) hgood'
        rw [find_snoc_same hf ht, find_snoc_other before (by rw [ht]; exact hlt.symm),
          find_snoc_other before (by rw [ht]; exact hst.symm), ← happ] at hstep
        have hcont : r = node_loop iter' id ((find utf8 labelName before).map (·.value)) (find utf8 shapeName before) (some a.value) := by
          rw [hr, hf]
          apply loop_cont
          simp [node_loop.body, hnext, m.as_bytes, hattr']
        rw [hcont]
        exact hstep
    have hattr' : node_attribute (utf8 a.name) = ok none := by rw [hattr]; simp [hl, hs, ht]
    refine .inl ⟨⟨a.line, .UnsupportedAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
      by simp [nodeNames, hl, hs, ht], hgood⟩
    rw [hr]
    apply loop_done
    simp [node_loop.body, hnext, m.as_bytes, hattr', unsupported, ReadError.new]

private theorem edge_loop_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (source target : NodeId) (rest : List Attribute) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Attribute) (before : List Attribute), iter.val = rest →
      ValuesFit (before ++ rest) → NamesAreGood utf8 edgeNames before →
      let r := edge_loop iter source target ((find utf8 labelName before).map (·.value))
      (∃ error, r = ok (.Err error) ∧ IsFirstProblem utf8 edgeNames (before ++ rest) error) ∨
        ∃ e, r = ok (.Ok e) ∧ ¬ IsBad utf8 edgeNames (before ++ rest) ∧ e.from = source ∧ e.to = target ∧
          e.label = written utf8 labelName (before ++ rest) := by
  induction rest with
  | nil =>
    intro iter before hiter hfit hgood r
    have hr : r = loop (fun x => edge_loop.body source target x.1 x.2) (iter, _) := rfl
    simp only [List.append_nil] at hfit ⊢
    have hnone : ∀ a, find utf8 shapeName before = some a → False := by
      intro a h
      obtain ⟨hname, x, y, hsplit⟩ := find_eq_some h
      refine hgood x a y hsplit (.inl ?_)
      rw [hname]
      decide
    refine .inr ⟨⟨source, target, written utf8 labelName before⟩, ?_,
      not_isBad hgood fun a h => (hnone a h).elim, rfl, rfl, rfl⟩
    rw [hr]
    apply loop_done
    simp [edge_loop.body, next_nil iter hiter, edge_label_eq m _ hfit, fraktory_domain.attractor.edge.Edge.new]
  | cons a rest ih =>
    intro iter before hiter hfit hgood r
    have hr : r = loop (fun x => edge_loop.body source target x.1 x.2) (iter, _) := rfl
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter a rest hiter
    have happ : before ++ a :: rest = (before ++ [a]) ++ rest := by simp
    have hbody (label : Option String) : edge_loop.body source target iter label =
        if (utf8 a.name).val = labelName then
          if label.isSome then ok (.done (.Err ⟨a.line, .DuplicateAttribute a.name⟩))
          else ok (.cont (iter', some a.value))
        else ok (.done (.Err ⟨a.line, .UnsupportedAttribute a.name⟩)) := by
      have hlabel : (Array.to_slice (Array.make 5#usize [108#u8, 97#u8, 98#u8, 101#u8, 108#u8])).val = labelName := by
        simp [labelName, Array.to_slice, Array.make]
      simp only [edge_loop.body, hnext, bind_ok, m.as_bytes, lift, equal_eq, hlabel]
      by_cases h : (utf8 a.name).val = labelName <;> cases label <;>
        simp [h, unsupported, duplicate, ReadError.new]
    by_cases hl : (utf8 a.name).val = labelName
    · cases hf : find utf8 labelName before with
      | some b =>
        obtain ⟨b, hb, hbname⟩ := find_isSome (by simp [hf] : (find utf8 labelName before).isSome)
        refine .inl ⟨⟨a.line, .DuplicateAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
          ⟨b, hb, hbname.trans hl.symm⟩, hgood⟩
        rw [hr, hf]
        apply loop_done
        simp [hbody, hl]
      | none =>
        have hgood' := namesAreGood_snoc hgood (a := a) (by
          rintro (h | ⟨b, hb, hbname⟩)
          · exact h (by simp [hl, edgeNames])
          · exact find_eq_none hf b hb (hbname.trans hl))
        have hstep := ih iter' (before ++ [a]) hiter' (happ ▸ hfit) hgood'
        rw [find_snoc_same hf hl, ← happ] at hstep
        have hcont : r = edge_loop iter' source target (some a.value) := by
          rw [hr, hf]
          apply loop_cont
          simp [hbody, hl]
        rw [hcont]
        exact hstep
    · refine .inl ⟨⟨a.line, .UnsupportedAttribute a.name⟩, ?_, before, a, rest, rfl, rfl, rfl,
        by simp [edgeNames, hl], hgood⟩
      rw [hr]
      apply loop_done
      simp [hbody, hl]

/-! ## 文の並びのループ -/

/-- 文の属性。 -/
def attributesOf : Statement → List Attribute
  | .Node _ _ attributes => attributes.val
  | .Edge _ _ _ attributes => attributes.val

/-- どの文のどの属性の値も、`Usize.max` バイトに収まる。

Rust の `String` の長さは `isize::MAX` 以下で、`isize::MAX` は `usize::MAX` 以下なので、実行時の入力はどれもこれを満たす。
上限のない Lean の `String` で述べるために要る前提で、`build` の入力を狭めるものではない。 -/
def AllStringsFit (statements : List Statement) : Prop := ∀ s ∈ statements, ValuesFit (attributesOf s)

/-- 文に書ける属性の名前。 -/
def namesOf : Statement → List (List Std.U8)
  | .Node .. => nodeNames
  | .Edge .. => edgeNames

/-- 文に、問題のある属性がある。 -/
def IsBadStatement (utf8 : String → Slice Std.U8) (s : Statement) : Prop := IsBad utf8 (namesOf s) (attributesOf s)

/-- `error` は、文の並びの最初の問題を指す。 -/
def IsFirstProblemOf (utf8 : String → Slice Std.U8) (statements : List Statement) (error : ReadError) : Prop :=
  ∃ before s after, statements = before ++ s :: after ∧ (∀ t ∈ before, ¬ IsBadStatement utf8 t) ∧
    IsFirstProblem utf8 (namesOf s) (attributesOf s) error

private theorem node_eq (id : NodeId) (attributes : alloc.vec.Vec Attribute) :
    node id attributes = node_loop attributes id none none none := by
  unfold node alloc.vec.IntoIteratorVec.into_iter
  exact bind_ok _ _

private theorem edge_eq (source target : NodeId) (attributes : alloc.vec.Vec Attribute) :
    edge source target attributes = edge_loop attributes source target none := by
  unfold edge alloc.vec.IntoIteratorVec.into_iter
  exact bind_ok _ _

private theorem node_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (id : NodeId) (attributes : alloc.vec.Vec Attribute) (hfit : ValuesFit attributes.val) :
    (∃ error, node id attributes = ok (.Err error) ∧ IsFirstProblem utf8 nodeNames attributes.val error) ∨
      ∃ n, node id attributes = ok (.Ok n) ∧ ¬ IsBad utf8 nodeNames attributes.val ∧ n.id = id ∧
        KeepsText utf8 attributes.val n := by
  rw [node_eq]
  exact node_loop_spec m id _ _ [] rfl hfit (namesAreGood_nil _ _)

private theorem edge_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (source target : NodeId) (attributes : alloc.vec.Vec Attribute) (hfit : ValuesFit attributes.val) :
    (∃ error, edge source target attributes = ok (.Err error) ∧ IsFirstProblem utf8 edgeNames attributes.val error) ∨
      ∃ e, edge source target attributes = ok (.Ok e) ∧ ¬ IsBad utf8 edgeNames attributes.val ∧ e.from = source ∧
        e.to = target ∧ e.label = written utf8 labelName attributes.val := by
  rw [edge_eq]
  exact edge_loop_spec m source target _ _ [] rfl hfit (namesAreGood_nil _ _)

private theorem isFirstProblemOf_cons {utf8 : String → Slice Std.U8} {s : Statement} {rest : List Statement}
    {error : ReadError} (hs : ¬ IsBadStatement utf8 s) (h : IsFirstProblemOf utf8 rest error) :
    IsFirstProblemOf utf8 (s :: rest) error := by
  obtain ⟨before, t, after, rfl, hbefore, ht⟩ := h
  exact ⟨s :: before, t, after, rfl, List.forall_mem_cons.mpr ⟨hs, hbefore⟩, ht⟩

private theorem build_loop_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (rest : List Statement) (hfit : AllStringsFit rest) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Statement) (nodes : alloc.vec.Vec ParsedNode)
      (edges : alloc.vec.Vec ParsedEdge), iter.val = rest → nodes.val.length + rest.length ≤ Usize.max →
      edges.val.length + rest.length ≤ Usize.max →
      (∃ error, build_loop iter nodes edges = ok (.Err error) ∧ IsFirstProblemOf utf8 rest error) ∨
        ∃ graph, build_loop iter nodes edges = ok (.Ok graph) ∧ ∀ s ∈ rest, ¬ IsBadStatement utf8 s := by
  induction rest with
  | nil =>
    intro iter nodes edges hiter _ _
    refine .inr ⟨⟨nodes, edges⟩, ?_, by simp⟩
    unfold build_loop
    apply loop_done
    simp [build_loop.body, next_nil iter hiter, ParsedGraph.new]
  | cons s rest ih =>
    intro iter nodes edges hiter hnodes hedges
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter s rest hiter
    simp only [List.length_cons] at hnodes hedges
    obtain ⟨hs, hrest⟩ := List.forall_mem_cons.mp hfit
    cases s with
    | Node line id attributes =>
      have hbody := body_node nodes edges hnext
      rcases node_spec m id attributes hs with ⟨error, hread, hfirst⟩ | ⟨n, hread, hgood, -, -⟩ <;>
        simp only [hread, bind_ok] at hbody
      · refine .inl ⟨error, ?_, [], _, rest, rfl, by simp, hfirst⟩
        unfold build_loop
        exact loop_done hbody
      · obtain ⟨pushed, hpush, hval⟩ := push_fits nodes ⟨n, line⟩ (by scalar_tac)
        simp only [hpush, bind_ok] at hbody
        have hcont : build_loop iter nodes edges = build_loop iter' pushed edges := by
          unfold build_loop
          exact loop_cont hbody
        rw [hcont]
        rcases ih hrest iter' pushed edges hiter' (by simp [hval]; scalar_tac) (by scalar_tac) with
          ⟨error, h, hfirst⟩ | ⟨graph, h, hall⟩
        · exact .inl ⟨error, h, isFirstProblemOf_cons hgood hfirst⟩
        · exact .inr ⟨graph, h, List.forall_mem_cons.mpr ⟨hgood, hall⟩⟩
    | Edge line source target attributes =>
      have hbody := body_edge nodes edges hnext
      rcases edge_spec m source target attributes hs with ⟨error, hread, hfirst⟩ | ⟨e, hread, hgood, -, -, -⟩ <;>
        simp only [hread, bind_ok] at hbody
      · refine .inl ⟨error, ?_, [], _, rest, rfl, by simp, hfirst⟩
        unfold build_loop
        exact loop_done hbody
      · obtain ⟨pushed, hpush, hval⟩ := push_fits edges ⟨e, line⟩ (by scalar_tac)
        simp only [hpush, bind_ok] at hbody
        have hcont : build_loop iter nodes edges = build_loop iter' nodes pushed := by
          unfold build_loop
          exact loop_cont hbody
        rw [hcont]
        rcases ih hrest iter' nodes pushed hiter' (by scalar_tac) (by simp [hval]; scalar_tac) with
          ⟨error, h, hfirst⟩ | ⟨graph, h, hall⟩
        · exact .inl ⟨error, h, isFirstProblemOf_cons hgood hfirst⟩
        · exact .inr ⟨graph, h, List.forall_mem_cons.mpr ⟨hgood, hall⟩⟩

private theorem build_spec {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (statements : alloc.vec.Vec Statement) (hfit : AllStringsFit statements.val) :
    (∃ error, build statements = ok (.Err error) ∧ IsFirstProblemOf utf8 statements.val error) ∨
      ∃ graph, build statements = ok (.Ok graph) ∧ ∀ s ∈ statements.val, ¬ IsBadStatement utf8 s := by
  have hlen : statements.val.length ≤ Usize.max := statements.property
  rw [build_eq]
  exact build_loop_spec m _ hfit _ _ _ rfl (by simp) (by simp)

private theorem isFirstProblem_isBad {utf8 : String → Slice Std.U8} {names : List (List Std.U8)}
    {attributes : List Attribute} {error : ReadError} (h : IsFirstProblem utf8 names attributes error) :
    IsBad utf8 names attributes := by
  obtain ⟨before, a, after, heq, -, hreason⟩ := h
  refine ⟨before, a, after, heq, ?_⟩
  cases hr : error.reason <;> simp only [hr] at hreason
  case UnsupportedAttribute => exact .inl (.inl hreason.2.1)
  case DuplicateAttribute => exact .inl (.inr hreason.2.1)
  case InvalidShape reason => exact .inr ⟨hreason.1, reason, hreason.2.1⟩

/-! ## 標準ライブラリの関数が何を返しても成り立つ定理 -/

/-- node の文の行と id。 -/
def nodeHead : Statement → Option (Std.Usize × NodeId)
  | .Node line id _ => some (line, id)
  | .Edge .. => none

/-- 辺の文の行と両端。 -/
def edgeHead : Statement → Option (Std.Usize × NodeId × NodeId)
  | .Node .. => none
  | .Edge line source target _ => some (line, source, target)

private theorem node_new_id {id : NodeId} {label : Option fraktory_domain.attractor.label.node_label.NodeLabel}
    {shape : Option Shape} {handler_type : Option fraktory_domain.attractor.handler.handler_type.HandlerType} {n : Node}
    (h : Node.new id label shape handler_type = ok n) : n.id = id := by
  unfold Node.new at h
  simp only [lift, bind_ok] at h
  obtain ⟨handler, -, h⟩ := bind_eq_ok h
  have hid := congrArg (fun r => (r : Result Node) ⦃ x => x.id = id ⦄) h
  simpa using hid

/-- 属性が残っているうちは、`node` は読み終わらない。 -/
private theorem node_body_cons {id : NodeId} {iter iter' : alloc.vec.into_iter.IntoIter Attribute} {a : Attribute}
    {label handler_type : Option String} {shape : Option Attribute}
    {y : ControlFlow (alloc.vec.into_iter.IntoIter Attribute × Option String × Option Attribute × Option String)
      (core.result.Result Node ReadError)}
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some a, iter'))
    (h : node_loop.body id iter label shape handler_type = ok y) :
    (∃ error, y = .done (.Err error)) ∨ ∃ rest, y = .cont (iter', rest) := by
  simp only [node_loop.body, hnext, bind_ok, unsupported, duplicate, ReadError.new] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  obtain ⟨o, -, h⟩ := bind_eq_ok h
  have hs : ok y ⦃ y => (∃ error, y = .done (.Err error)) ∨ ∃ rest, y = .cont (iter', rest) ⦄ := by
    rw [← h]
    cases o with
    | none => simp
    | some known => cases known <;> dsimp only <;> split <;> simp
  simpa using hs

private theorem node_loop_id (id : NodeId) (rest : List Attribute) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Attribute) (label : Option String) (shape : Option Attribute)
      (handler_type : Option String) (n : Node), iter.val = rest →
      node_loop iter id label shape handler_type = ok (.Ok n) → n.id = id := by
  induction rest with
  | nil =>
    intro iter label shape handler_type n hiter h
    unfold node_loop at h
    rcases loop_ok h with hstep | ⟨x', hstep, -⟩ <;>
      simp only [node_loop.body, next_nil iter hiter, bind_ok] at hstep <;>
      obtain ⟨r, -, hstep⟩ := bind_eq_ok hstep <;> rcases r with s | e <;> try (simp at hstep; done)
    all_goals
      dsimp only at hstep
      obtain ⟨_, -, hstep⟩ := bind_eq_ok hstep
      obtain ⟨_, -, hstep⟩ := bind_eq_ok hstep
      obtain ⟨read, hread, hstep⟩ := bind_eq_ok hstep
      simp at hstep
    subst hstep
    exact node_new_id hread
  | cons a rest ih =>
    intro iter label shape handler_type n hiter h
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter a rest hiter
    unfold node_loop at h
    rcases loop_ok h with hstep | ⟨x', hstep, hrest⟩ <;>
      rcases node_body_cons hnext hstep with ⟨error, hy⟩ | ⟨state, hy⟩ <;> try (simp at hy; done)
    simp only [ControlFlow.cont.injEq] at hy
    subst hy
    exact ih iter' _ _ _ n hiter' hrest

private theorem node_id {id : NodeId} {attributes : alloc.vec.Vec Attribute} {n : Node}
    (h : node id attributes = ok (.Ok n)) : n.id = id := by
  rw [node_eq] at h
  exact node_loop_id id _ attributes _ _ _ n rfl h

private theorem edge_body_cons {source target : NodeId} {iter iter' : alloc.vec.into_iter.IntoIter Attribute}
    {a : Attribute} {label : Option String}
    {y : ControlFlow (alloc.vec.into_iter.IntoIter Attribute × Option String) (core.result.Result Edge ReadError)}
    (hnext : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some a, iter'))
    (h : edge_loop.body source target iter label = ok y) :
    (∃ error, y = .done (.Err error)) ∨ ∃ rest, y = .cont (iter', rest) := by
  simp only [edge_loop.body, hnext, bind_ok, unsupported, duplicate, ReadError.new, lift, equal_eq] at h
  obtain ⟨b, -, h⟩ := bind_eq_ok h
  have hs : ok y ⦃ y => (∃ error, y = .done (.Err error)) ∨ ∃ rest, y = .cont (iter', rest) ⦄ := by
    rw [← h]
    split <;> [split; skip] <;> simp
  simpa using hs

private theorem edge_loop_ends (source target : NodeId) (rest : List Attribute) :
    ∀ (iter : alloc.vec.into_iter.IntoIter Attribute) (label : Option String) (e : Edge), iter.val = rest →
      edge_loop iter source target label = ok (.Ok e) → e.from = source ∧ e.to = target := by
  induction rest with
  | nil =>
    intro iter label e hiter h
    unfold edge_loop at h
    rcases loop_ok h with hstep | ⟨x', hstep, -⟩ <;>
      simp only [edge_loop.body, next_nil iter hiter, bind_ok, fraktory_domain.attractor.edge.Edge.new] at hstep <;>
      obtain ⟨_, -, hstep⟩ := bind_eq_ok hstep <;> simp at hstep
    subst hstep
    exact ⟨rfl, rfl⟩
  | cons a rest ih =>
    intro iter label e hiter h
    obtain ⟨iter', hnext, hiter'⟩ := next_cons iter a rest hiter
    unfold edge_loop at h
    rcases loop_ok h with hstep | ⟨x', hstep, hrest⟩ <;>
      rcases edge_body_cons hnext hstep with ⟨error, hy⟩ | ⟨state, hy⟩ <;> try (simp at hy; done)
    simp only [ControlFlow.cont.injEq] at hy
    subst hy
    exact ih iter' _ e hiter' hrest

private theorem edge_ends {source target : NodeId} {attributes : alloc.vec.Vec Attribute} {e : Edge}
    (h : edge source target attributes = ok (.Ok e)) : e.from = source ∧ e.to = target := by
  rw [edge_eq] at h
  exact edge_loop_ends source target _ attributes _ e rfl h

-- Quint: models/attractor/dot.qnt :: nodesFollowStatements
/-- node は、node の文と同じ順、同じ数、同じ行、同じ id で並ぶ。 -/
theorem nodesFollowStatements {statements : alloc.vec.Vec Statement} {graph : ParsedGraph}
    (h : build statements = ok (.Ok graph)) :
    graph.nodes.val.map (fun n => (n.line, n.node.id)) = statements.val.filterMap nodeHead := by
  have hreads := build_reads h
  clear h
  generalize statements.val = ss at hreads ⊢
  generalize graph.nodes.val = ns at hreads ⊢
  generalize graph.edges.val = es at hreads
  induction hreads with
  | nil => rfl
  | node hread _ ih => simp [nodeHead, ih, node_id hread]
  | edge _ _ ih => simpa [List.filterMap_cons, nodeHead] using ih

-- Quint: models/attractor/dot.qnt :: edgesFollowStatements
/-- 辺は、辺の文と同じ順、同じ数、同じ行、同じ両端で並ぶ。 -/
theorem edgesFollowStatements {statements : alloc.vec.Vec Statement} {graph : ParsedGraph}
    (h : build statements = ok (.Ok graph)) :
    graph.edges.val.map (fun e => (e.line, e.edge.from, e.edge.to)) = statements.val.filterMap edgeHead := by
  have hreads := build_reads h
  clear h
  generalize statements.val = ss at hreads ⊢
  generalize graph.nodes.val = ns at hreads
  generalize graph.edges.val = es at hreads ⊢
  induction hreads with
  | nil => rfl
  | node _ _ ih => simpa [List.filterMap_cons, edgeHead] using ih
  | edge hread _ ih => simp [edgeHead, ih, edge_ends hread]

/-- `id` の node の文か。 -/
def statesNode (id : NodeId) : Statement → Bool
  | .Node _ stated _ => decide (stated = id)
  | .Edge .. => false

-- Quint: models/attractor/dot.qnt :: repeatedNodesAreKept
/-- どの id についても、node の数は、その id の node の文の数と等しい。上書きも併合もしない。 -/
theorem repeatedNodesAreKept {statements : alloc.vec.Vec Statement} {graph : ParsedGraph}
    (h : build statements = ok (.Ok graph)) (id : NodeId) :
    graph.nodes.val.countP (fun n => decide (n.node.id = id)) =
      statements.val.countP (statesNode id) := by
  have hreads := build_reads h
  clear h
  generalize statements.val = ss at hreads ⊢
  generalize graph.nodes.val = ns at hreads ⊢
  generalize graph.edges.val = es at hreads
  induction hreads with
  | nil => rfl
  | node hread _ ih => simp [List.countP_cons, statesNode, ih, node_id hread]
  | edge _ _ ih => simpa [List.countP_cons, statesNode] using ih

-- Quint: models/attractor/dot.qnt :: undeclaredEndsAreNotAdded
/-- 読んだ node には、必ず同じ id の node の文がある。辺だけに出る id の node を足さない。 -/
theorem undeclaredEndsAreNotAdded {statements : alloc.vec.Vec Statement} {graph : ParsedGraph}
    (h : build statements = ok (.Ok graph)) :
    ∀ n ∈ graph.nodes.val, ∃ line attributes, .Node line n.node.id attributes ∈ statements.val := by
  intro n hn
  have hmem : (n.line, n.node.id) ∈ statements.val.filterMap nodeHead := by
    rw [← nodesFollowStatements h]
    exact List.mem_map.mpr ⟨n, hn, rfl⟩
  obtain ⟨s, hs, hhead⟩ := List.mem_filterMap.mp hmem
  cases s with
  | Node line id attributes =>
    simp only [nodeHead, Option.some.injEq, Prod.mk.injEq] at hhead
    exact ⟨line, attributes, by rw [← hhead.2]; exact hs⟩
  | Edge => simp [nodeHead] at hhead

-- Quint: models/attractor/dot.qnt :: rejectionHasNoGraph
/-- 値を返したら、誤りがあることと、結果がないことは同じ。 -/
theorem rejectionHasNoGraph {statements : alloc.vec.Vec Statement}
    {r : core.result.Result ParsedGraph ReadError} (h : build statements = ok r) :
    (∃ error, build statements = ok (.Err error)) ↔ ¬ ∃ graph, build statements = ok (.Ok graph) := by
  rw [h]
  cases r <;> simp

/-! ## 標準ライブラリの関数の振る舞いを前提にする定理 -/

/-- 辺は、書いた `label` をそのまま持つ。空の `label` は、書かないのと同じ。 -/
def EdgeKeepsText (utf8 : String → Slice Std.U8) (attributes : List Attribute) (e : Edge) : Prop :=
  e.label = written utf8 labelName attributes

/-- node の文の属性。 -/
def nodeAttributes : Statement → Option (List Attribute)
  | .Node _ _ attributes => some attributes.val
  | .Edge .. => none

/-- 辺の文の属性。 -/
def edgeAttributes : Statement → Option (List Attribute)
  | .Node .. => none
  | .Edge _ _ _ attributes => some attributes.val

-- Quint: models/attractor/dot.qnt :: emptyTextMeansUnwritten
/-- 書いた値はそのまま残る。空の `label` と `type` は書かないのと同じ。形を書かなければ `Box`。
前提の `hfit` は、Rust の `String` ならいつも成り立つ（`len() ≤ isize::MAX ≤ usize::MAX`。`AllStringsFit` を参照）。 -/
theorem emptyTextMeansUnwritten {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    {statements : alloc.vec.Vec Statement} {graph : ParsedGraph} (hfit : AllStringsFit statements.val)
    (h : build statements = ok (.Ok graph)) :
    List.Forall₂ (fun attributes n => KeepsText utf8 attributes n.node) (statements.val.filterMap nodeAttributes)
        graph.nodes.val ∧
      List.Forall₂ (fun attributes e => EdgeKeepsText utf8 attributes e.edge)
        (statements.val.filterMap edgeAttributes) graph.edges.val := by
  have hreads := build_reads h
  clear h
  generalize statements.val = ss at hreads hfit ⊢
  generalize graph.nodes.val = ns at hreads ⊢
  generalize graph.edges.val = es at hreads ⊢
  induction hreads with
  | nil => exact ⟨.nil, .nil⟩
  | @node line id attributes n rest nodes edges hread _ ih =>
    obtain ⟨hs, hrest⟩ := List.forall_mem_cons.mp hfit
    refine ⟨.cons ?_ (ih hrest).1, (ih hrest).2⟩
    rcases node_spec m id attributes hs with ⟨error, h, -⟩ | ⟨n', h, -, -, hkeep⟩ <;> rw [hread] at h
    · simp at h
    · obtain rfl : n = n' := by simpa using h
      exact hkeep
  | @edge line source target attributes e rest nodes edges hread _ ih =>
    obtain ⟨hs, hrest⟩ := List.forall_mem_cons.mp hfit
    refine ⟨(ih hrest).1, .cons ?_ (ih hrest).2⟩
    rcases edge_spec m source target attributes hs with ⟨error, h, -⟩ | ⟨e', h, -, -, -, hkeep⟩ <;> rw [hread] at h
    · simp at h
    · obtain rfl : e = e' := by simpa using h
      exact hkeep

-- Quint: models/attractor/dot.qnt :: problemsAreRejected
/-- `build` は panic せず、問題のある文が1つでもあれば拒み、1つもなければ読む。
前提の `hfit` は、Rust の `String` ならいつも成り立つ（`len() ≤ isize::MAX ≤ usize::MAX`。`AllStringsFit` を参照）。 -/
theorem problemsAreRejected {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    (statements : alloc.vec.Vec Statement) (hfit : AllStringsFit statements.val) :
    ((∃ s ∈ statements.val, IsBadStatement utf8 s) → ∃ error, build statements = ok (.Err error)) ∧
      ((∀ s ∈ statements.val, ¬ IsBadStatement utf8 s) → ∃ graph, build statements = ok (.Ok graph)) := by
  rcases build_spec m statements hfit with ⟨error, h, before, s, after, heq, -, hfirst⟩ | ⟨graph, h, hgood⟩
  · refine ⟨fun _ => ⟨error, h⟩, fun hgood => ?_⟩
    exact absurd (isFirstProblem_isBad hfirst) (hgood s (by simp [heq]))
  · refine ⟨fun ⟨s, hs, hbad⟩ => ?_, fun _ => ⟨graph, h⟩⟩
    exact absurd hbad (hgood s hs)

-- Quint: models/attractor/dot.qnt :: firstProblemIsReported
/-- 誤りの行と理由は、問題のある最初の文の、最初の問題のもの。
前提の `hfit` は、Rust の `String` ならいつも成り立つ（`len() ≤ isize::MAX ≤ usize::MAX`。`AllStringsFit` を参照）。 -/
theorem firstProblemIsReported {text : String → Str} {utf8 : String → Slice Std.U8} (m : StringModel text utf8)
    {statements : alloc.vec.Vec Statement} {error : ReadError} (hfit : AllStringsFit statements.val)
    (h : build statements = ok (.Err error)) :
    IsFirstProblemOf utf8 statements.val error := by
  rcases build_spec m statements hfit with ⟨error', h', hfirst⟩ | ⟨graph, h', -⟩ <;> rw [h] at h'
  · obtain rfl : error = error' := by simpa using h'
    exact hfirst
  · simp at h'

end fraktory_dot.build
