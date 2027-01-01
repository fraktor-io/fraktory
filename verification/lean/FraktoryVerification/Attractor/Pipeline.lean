import FraktoryVerification.Attractor.Bytes
import FraktoryVerification.Attractor.Graph
open Aeneas Aeneas.Std Result

/-!
`Pipeline::new` が、`models/attractor/pipeline.qnt` の不変条件を、どの長さの node と辺の並びでも満たすことを示す。
定理の名前は不変条件の名前と同じにしている。

| 不変条件 | 定理 |
| --- | --- |
| `pipelineSatisfiesAllRules` | `pipelineSatisfiesAllRules` |
| `startAndExitAreTheOnlyMatches` | `startAndExitAreTheOnlyMatches` |
| `pipelineKeepsGivenNodesAndEdges` | `pipelineKeepsGivenNodesAndEdges` |
| `triedPipelineIsBuiltOrRejected` | `triedPipelineIsBuiltOrRejected` |
| `rejectionHasReasons` | `rejectionHasReasons` |
| `reasonsAreTrue` | `reasonsAreTrue` |
| `reasonsAreComplete` | `reasonsAreComplete` |
| `reasonsAreCounted` | `reasonsAreCounted` |

証明の筋: 部分の関数がモデルの規則の関数と同じ結果を返すことを示し、それを合成して、返る理由の並びが順序も含めて
`pipelineErrors` と同じになることを示す（`new_spec`）。不変条件はその並びの性質として示す。着けることは、モデルでは辺で閉じた
id の集合で、ここでは辺をたどる関係の反射推移閉包（`Reaches`）で表す。2つが同値であることは、ここでは証明していない。

前提は3つある。
- `StringModel`（`Graph.lean`）: `String` の `==` と `clone`、`Option` の `clone` の振る舞い。
- `BytesAre`: `NodeId` の `as_str` と `as_bytes` の振る舞い。バイト列 `utf8 id` が id の文字列の UTF-8 であることは、Rust の型と
  試験、MBT が守る。
- `Fits`: 理由の並びの長さ（多くても node の数 × 2 + 辺の数 × 4 + 2）が `usize` に収まる。

`StringModel` と `BytesAre` を同時に満たす関数があることは、`graph_string_model_and_bytes_are_jointly_satisfiable` で示す。
-/

namespace fraktory_domain.attractor.pipeline

open node edge node_id graph shape graph_error pipeline_error

deriving instance DecidableEq for PipelineError

/-- `as_str` と `as_bytes` が panic せず、id の UTF-8 のバイト列 `utf8 id` を返すこと。 -/
def BytesAre (utf8 : NodeId → Slice Std.U8) : Prop :=
  ∀ id : String, ∃ text, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref id = ok text ∧
    core.str.Str.as_bytes text = ok (utf8 id)

/-! ## 開始の候補 -/

/-- 識別子が `start` か `Start` のどちらか。 -/
def NamedStart (utf8 : NodeId → Slice Std.U8) (id : NodeId) : Prop :=
  (utf8 id).val = [115#u8, 116#u8, 97#u8, 114#u8, 116#u8] ∨ (utf8 id).val = [83#u8, 116#u8, 97#u8, 114#u8, 116#u8]

/-- `names_start_node` は、開始の綴りのときだけ真を返す。 -/
theorem names_start_node_spec {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (id : NodeId) :
    names_start_node id ⦃ r => r = true ↔ NamedStart utf8 id ⦄ := by
  obtain ⟨text, htext, hbytes⟩ := h id
  unfold names_start_node NodeId.as_str
  simp only [htext, hbytes, bind_ok, lift]
  apply WP.spec_bind (bytes.equal_spec _ _)
  intro b hb
  split
  · rename_i hbt
    simp only [WP.spec_ok, true_iff]
    exact .inl (by simpa [Array.to_slice, Array.make] using hb.mp hbt)
  · rename_i hbf
    apply WP.spec_mono (bytes.equal_spec _ _)
    intro r hr
    rw [hr]
    constructor
    · exact fun he => .inr (by simpa [Array.to_slice, Array.make] using he)
    · rintro (he | he)
      · exact absurd (hb.mpr (by simpa [Array.to_slice, Array.make] using he)) hbf
      · simpa [Array.to_slice, Array.make] using he

/-- 形か識別子のどちらかが合う node。両方が合っても1つの node である。 -/
def IsStart (utf8 : NodeId → Slice Std.U8) (n : Node) : Prop := n.shape = .Mdiamond ∨ NamedStart utf8 n.id

open Classical in
/-- 開始の候補。並びの順に全部入る。 -/
noncomputable def startNodes (utf8 : NodeId → Slice Std.U8) (nodes : List Node) : List Node :=
  nodes.filter fun n => decide (IsStart utf8 n)

/-- 候補の id を並びの順に全部集め、最後に見つけた位置は候補を指す。 -/
theorem find_start_node_loop_spec (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8)
    (nodes : Slice Node) :
    find_start_node_loop ⟨⟨nodes, 0⟩, 0#usize⟩ 0#usize (alloc.vec.Vec.new NodeId) ⦃ r =>
      r.2.val = (startNodes utf8 nodes.val).map Node.id ∧
      (r.2.val ≠ [] → ∃ hp : r.1.val < nodes.val.length, IsStart utf8 nodes.val[r.1.val]) ⦄ := by
  unfold find_start_node_loop
  apply loop.spec_decr_nat
    (fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Node) × Std.Usize × alloc.vec.Vec NodeId) =>
      nodes.length - x.1.iter.i)
    (fun x => x.1.iter.slice = nodes ∧ x.1.iter.i ≤ nodes.length ∧ x.1.count.val = x.1.iter.i ∧
      x.2.2.val = (startNodes utf8 (nodes.val.take x.1.iter.i)).map Node.id ∧
      (x.2.2.val ≠ [] → ∃ hp : x.2.1.val < nodes.val.length, IsStart utf8 nodes.val[x.2.1.val]))
  · rintro ⟨⟨⟨slice, i⟩, count⟩, position, found⟩ ⟨hs, hi, hc, hfound, hpos⟩
    dsimp only at hs hi hc hfound hpos
    subst hs
    have hmax : slice.val.length ≤ Usize.max := slice.property
    unfold find_start_node_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
    dsimp only [core.iter.traits.iterator.IteratorSliceIter]
    unfold core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      have hlen : found.val.length ≤ i := by
        rw [hfound, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      have htake : startNodes utf8 (slice.val.take (i + 1)) =
          startNodes utf8 (slice.val.take i) ++ startNodes utf8 [slice.val[i]] := by
        rw [← List.take_append_getElem hlt', startNodes, List.filter_append]; rfl
      simp only [bind_ok]
      step as ⟨ count1, hcount1 ⟩
      simp only [Node.impl.shape, Node.impl.id, bind_ok, clone_id m]
      generalize hn : slice[i] = n
      replace hn : slice.val[i] = n := hn
      rw [hn] at htake
      have hpush := alloc.vec.Vec.push_spec found n.id (by scalar_tac)
      have hit : IsStart utf8 n → ∀ found1 : alloc.vec.Vec NodeId, found1.val = found.val ++ [n.id] →
          found1.val = (startNodes utf8 (slice.val.take (i + 1))).map Node.id := by
        intro hstart found1 hfound1
        rw [hfound1, htake, hfound]
        simp [startNodes, hstart]
      have here : IsStart utf8 n → ∃ hp : count.val < slice.val.length, IsStart utf8 slice.val[count.val] :=
        fun hstart => ⟨by simpa [hc] using hlt', by simpa [hc, hn] using hstart⟩
      have miss : ¬ IsStart utf8 n →
          startNodes utf8 (slice.val.take (i + 1)) = startNodes utf8 (slice.val.take i) := by
        intro hnot
        rw [htake]
        simp [startNodes, hnot]
      obtain ⟨id, label, shape, handler⟩ := n
      cases shape
      case Mdiamond =>
        simp only [bind_ok, ite_true]
        apply WP.spec_bind hpush
        intro found1 hfound1
        exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, hit (.inl rfl) _ hfound1,
          fun _ => here (.inl rfl), by scalar_tac⟩
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ite_false]
        apply WP.spec_bind (names_start_node_spec h _)
        intro b hbn
        split
        · rename_i hbt
          apply WP.spec_bind hpush
          intro found1 hfound1
          exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, hit (.inr (hbn.mp hbt)) _ hfound1,
            fun _ => here (.inr (hbn.mp hbt)), by scalar_tac⟩
        · rename_i hbf
          refine (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, ?_, hpos, by scalar_tac⟩
          dsimp only
          rw [miss (by rintro (h1 | h1) <;> [cases h1; exact hbf (hbn.mpr h1)]), hfound]
    · rename_i hge
      have hall : slice.val.take i = slice.val := List.take_of_length_le (by scalar_tac)
      rw [hall] at hfound
      simp only [bind_ok]
      simpa using (⟨hfound, hpos⟩ : _ ∧ _)
  · refine ⟨rfl, Nat.zero_le _, rfl, ?_, ?_⟩ <;> simp [startNodes]

/-! ## 終端の候補 -/

/-- 識別子が `exit` か `end` のどちらか。 -/
def NamedExit (utf8 : NodeId → Slice Std.U8) (id : NodeId) : Prop :=
  (utf8 id).val = [101#u8, 120#u8, 105#u8, 116#u8] ∨ (utf8 id).val = [101#u8, 110#u8, 100#u8]

/-- `names_exit_node` は、終端の綴りのときだけ真を返す。 -/
theorem names_exit_node_spec {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (id : NodeId) :
    names_exit_node id ⦃ r => r = true ↔ NamedExit utf8 id ⦄ := by
  obtain ⟨text, htext, hbytes⟩ := h id
  unfold names_exit_node NodeId.as_str
  simp only [htext, hbytes, bind_ok, lift]
  apply WP.spec_bind (bytes.equal_spec _ _)
  intro b hb
  split
  · rename_i hbt
    simp only [WP.spec_ok, true_iff]
    exact .inl (by simpa [Array.to_slice, Array.make] using hb.mp hbt)
  · rename_i hbf
    apply WP.spec_mono (bytes.equal_spec _ _)
    intro r hr
    rw [hr]
    constructor
    · exact fun he => .inr (by simpa [Array.to_slice, Array.make] using he)
    · rintro (he | he)
      · exact absurd (hb.mpr (by simpa [Array.to_slice, Array.make] using he)) hbf
      · simpa [Array.to_slice, Array.make] using he

/-- 形か識別子のどちらかが合う node。両方が合っても1つの node である。 -/
def IsExit (utf8 : NodeId → Slice Std.U8) (n : Node) : Prop := n.shape = .Msquare ∨ NamedExit utf8 n.id

open Classical in
/-- 終端の候補。並びの順に全部入る。 -/
noncomputable def exitNodes (utf8 : NodeId → Slice Std.U8) (nodes : List Node) : List Node :=
  nodes.filter fun n => decide (IsExit utf8 n)

/-- 候補の id を並びの順に全部集め、最後に見つけた位置は候補を指す。 -/
theorem find_exit_node_loop_spec (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8)
    (nodes : Slice Node) :
    find_exit_node_loop ⟨⟨nodes, 0⟩, 0#usize⟩ 0#usize (alloc.vec.Vec.new NodeId) ⦃ r =>
      r.2.val = (exitNodes utf8 nodes.val).map Node.id ∧
      (r.2.val ≠ [] → ∃ hp : r.1.val < nodes.val.length, IsExit utf8 nodes.val[r.1.val]) ⦄ := by
  unfold find_exit_node_loop
  apply loop.spec_decr_nat
    (fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Node) × Std.Usize × alloc.vec.Vec NodeId) =>
      nodes.length - x.1.iter.i)
    (fun x => x.1.iter.slice = nodes ∧ x.1.iter.i ≤ nodes.length ∧ x.1.count.val = x.1.iter.i ∧
      x.2.2.val = (exitNodes utf8 (nodes.val.take x.1.iter.i)).map Node.id ∧
      (x.2.2.val ≠ [] → ∃ hp : x.2.1.val < nodes.val.length, IsExit utf8 nodes.val[x.2.1.val]))
  · rintro ⟨⟨⟨slice, i⟩, count⟩, position, found⟩ ⟨hs, hi, hc, hfound, hpos⟩
    dsimp only at hs hi hc hfound hpos
    subst hs
    have hmax : slice.val.length ≤ Usize.max := slice.property
    unfold find_exit_node_loop.body core.iter.adapters.enumerate.IteratorEnumerate.next
    dsimp only [core.iter.traits.iterator.IteratorSliceIter]
    unfold core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      have hlen : found.val.length ≤ i := by
        rw [hfound, List.length_map]
        exact (List.length_filter_le _ _).trans (by simp)
      have htake : exitNodes utf8 (slice.val.take (i + 1)) =
          exitNodes utf8 (slice.val.take i) ++ exitNodes utf8 [slice.val[i]] := by
        rw [← List.take_append_getElem hlt', exitNodes, List.filter_append]; rfl
      simp only [bind_ok]
      step as ⟨ count1, hcount1 ⟩
      simp only [Node.impl.shape, Node.impl.id, bind_ok, clone_id m]
      generalize hn : slice[i] = n
      replace hn : slice.val[i] = n := hn
      rw [hn] at htake
      have hpush := alloc.vec.Vec.push_spec found n.id (by scalar_tac)
      have hit : IsExit utf8 n → ∀ found1 : alloc.vec.Vec NodeId, found1.val = found.val ++ [n.id] →
          found1.val = (exitNodes utf8 (slice.val.take (i + 1))).map Node.id := by
        intro hexit found1 hfound1
        rw [hfound1, htake, hfound]
        simp [exitNodes, hexit]
      have here : IsExit utf8 n → ∃ hp : count.val < slice.val.length, IsExit utf8 slice.val[count.val] :=
        fun hexit => ⟨by simpa [hc] using hlt', by simpa [hc, hn] using hexit⟩
      have miss : ¬ IsExit utf8 n →
          exitNodes utf8 (slice.val.take (i + 1)) = exitNodes utf8 (slice.val.take i) := by
        intro hnot
        rw [htake]
        simp [exitNodes, hnot]
      obtain ⟨id, label, shape, handler⟩ := n
      cases shape
      case Msquare =>
        simp only [bind_ok, ite_true]
        apply WP.spec_bind hpush
        intro found1 hfound1
        exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, hit (.inl rfl) _ hfound1,
          fun _ => here (.inl rfl), by scalar_tac⟩
      all_goals
        simp only [bind_ok, Bool.false_eq_true, ite_false]
        apply WP.spec_bind (names_exit_node_spec h _)
        intro b hbn
        split
        · rename_i hbt
          apply WP.spec_bind hpush
          intro found1 hfound1
          exact (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, hit (.inr (hbn.mp hbt)) _ hfound1,
            fun _ => here (.inr (hbn.mp hbt)), by scalar_tac⟩
        · rename_i hbf
          refine (WP.spec_ok _).mpr ⟨rfl, by scalar_tac, by scalar_tac, ?_, hpos, by scalar_tac⟩
          dsimp only
          rw [miss (by rintro (h1 | h1) <;> [cases h1; exact hbf (hbn.mpr h1)]), hfound]
    · rename_i hge
      have hall : slice.val.take i = slice.val := List.take_of_length_le (by scalar_tac)
      rw [hall] at hfound
      simp only [bind_ok]
      simpa using (⟨hfound, hpos⟩ : _ ∧ _)
  · refine ⟨rfl, Nat.zero_le _, rfl, ?_, ?_⟩ <;> simp [exitNodes]

/-! ## 開始と終端のモデルの関数 -/

/-- 開始の候補の id。同じ id の node が2つあれば2回並ぶ。 -/
noncomputable def startIds (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) : alloc.vec.Vec NodeId :=
  .from ((startNodes utf8 nodes.val).map Node.id) (by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans nodes.property)

/-- モデルの `startErrors`。 -/
noncomputable def startErrors (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) : List PipelineError :=
  match startNodes utf8 nodes.val with
  | [] => [.MissingStart]
  | [_] => []
  | _ => [.MultipleStarts (startIds utf8 nodes)]

/-- 終端の候補の id。同じ id の node が2つあれば2回並ぶ。 -/
noncomputable def exitIds (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) : alloc.vec.Vec NodeId :=
  .from ((exitNodes utf8 nodes.val).map Node.id) (by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans nodes.property)

/-- モデルの `exitErrors`。 -/
noncomputable def exitErrors (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) : List PipelineError :=
  match exitNodes utf8 nodes.val with
  | [] => [.MissingExit]
  | [_] => []
  | _ => [.MultipleExits (exitIds utf8 nodes)]

/-! ## 開始と終端の選び方 -/

/-- `find_start_node` は panic しない。開始の候補がちょうど1つならその位置を、ほかではモデルの理由を返す。 -/
theorem find_start_node_spec (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : Slice Node) :
    find_start_node nodes ⦃ r =>
      match r with
      | .Ok p => ∃ hp : p.val < nodes.val.length, startNodes utf8 nodes.val = [nodes.val[p.val]]
      | .Err error => (startNodes utf8 nodes.val).length ≠ 1 ∧ startErrors utf8 nodes = [error] ⦄ := by
  unfold find_start_node core.slice.Slice.iter core.iter.traits.iterator.Iterator.enumerate.trait_default
    core.iter.traits.iterator.Iterator.enumerate.default
  simp only [bind_ok]
  apply WP.spec_bind (find_start_node_loop_spec m h nodes)
  rintro ⟨position, found⟩ ⟨hfound, hpos⟩
  dsimp only at hfound hpos ⊢
  have hlen : found.val.length = (startNodes utf8 nodes.val).length := by rw [hfound, List.length_map]
  have hids : found = startIds utf8 nodes := alloc.vec.Vec.ext _ _ (by rw [hfound, startIds, alloc.vec.Vec.from_val])
  rcases hs : startNodes utf8 nodes.val with _ | ⟨n, _ | ⟨n', rest⟩⟩
  · simp [startErrors, hlen, hs]
  · obtain ⟨hp, hstart⟩ := hpos (by rw [hfound, hs]; simp)
    have hmem : nodes.val[position.val] ∈ startNodes utf8 nodes.val :=
      List.mem_filter.mpr ⟨List.getElem_mem hp, by simpa using hstart⟩
    rw [hs, List.mem_singleton] at hmem
    simpa [hlen, hs] using ⟨hp, hmem.symm⟩
  · simp [startErrors, hlen, hs, ← hids]

/-- `find_exit_node` は panic しない。終端の候補がちょうど1つならその位置を、ほかではモデルの理由を返す。 -/
theorem find_exit_node_spec (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : Slice Node) :
    find_exit_node nodes ⦃ r =>
      match r with
      | .Ok p => ∃ hp : p.val < nodes.val.length, exitNodes utf8 nodes.val = [nodes.val[p.val]]
      | .Err error => (exitNodes utf8 nodes.val).length ≠ 1 ∧ exitErrors utf8 nodes = [error] ⦄ := by
  unfold find_exit_node core.slice.Slice.iter core.iter.traits.iterator.Iterator.enumerate.trait_default
    core.iter.traits.iterator.Iterator.enumerate.default
  simp only [bind_ok]
  apply WP.spec_bind (find_exit_node_loop_spec m h nodes)
  rintro ⟨position, found⟩ ⟨hfound, hpos⟩
  dsimp only at hfound hpos ⊢
  have hlen : found.val.length = (exitNodes utf8 nodes.val).length := by rw [hfound, List.length_map]
  have hids : found = exitIds utf8 nodes := alloc.vec.Vec.ext _ _ (by rw [hfound, exitIds, alloc.vec.Vec.from_val])
  rcases hs : exitNodes utf8 nodes.val with _ | ⟨n, _ | ⟨n', rest⟩⟩
  · simp [exitErrors, hlen, hs]
  · obtain ⟨hp, hexit⟩ := hpos (by rw [hfound, hs]; simp)
    have hmem : nodes.val[position.val] ∈ exitNodes utf8 nodes.val :=
      List.mem_filter.mpr ⟨List.getElem_mem hp, by simpa using hexit⟩
    rw [hs, List.mem_singleton] at hmem
    simpa [hlen, hs] using ⟨hp, hmem.symm⟩
  · simp [exitErrors, hlen, hs, ← hids]

/-! ## 辺の規則 -/

/-- モデルの `incomingErrors`。 -/
def incomingErrors (edges : List Edge) (start : NodeId) : List PipelineError :=
  (edges.filter fun e => decide (e.to = start)).map .StartHasIncoming

/-- モデルの `outgoingErrors`。 -/
def outgoingErrors (edges : List Edge) (exit : NodeId) : List PipelineError :=
  (edges.filter fun e => decide (e.from = exit)).map .ExitHasOutgoing

/-- `push_edges_into_start` は、開始に入る辺を、並びの順に1本1件で末尾に足す。 -/
theorem push_edges_into_start_spec (m : StringModel) (edges : Slice Edge) (start : NodeId)
    (errors : alloc.vec.Vec PipelineError) (hlen : errors.length + edges.length ≤ Usize.max) :
    push_edges_into_start edges start errors ⦃ r => r.val = errors.val ++ incomingErrors edges.val start ⦄ := by
  unfold push_edges_into_start SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    push_edges_into_start_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter Edge × alloc.vec.Vec PipelineError) => edges.length - x.1.i)
    (fun x => x.1.slice = edges ∧ x.1.i ≤ edges.length ∧ x.2.length ≤ errors.length + x.1.i ∧
      x.2.val ++ incomingErrors (edges.val.drop x.1.i) start = errors.val ++ incomingErrors edges.val start)
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨hs, hi, hacc, hinv⟩
    dsimp only at hs hi hacc hinv
    subst hs
    unfold push_edges_into_start_loop.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt', incomingErrors, List.filter_cons] at hinv
      simp only [bind_ok, Edge.impl.to, NodeId.Insts.CoreCmpPartialEqNodeId.eq]
      apply WP.spec_bind (m.eq_spec _ _)
      intro b hb
      split
      · rename_i hbt
        have hto : slice.val[i].to = start := hb.mp hbt
        simp only [clone_edge m, bind_ok]
        apply WP.spec_bind (alloc.vec.Vec.push_spec acc _ (by scalar_tac))
        intro acc1 hacc1
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac,
          by rw [hacc1, ← hinv]; simp [incomingErrors, hto]; rfl⟩, by scalar_tac⟩
      · rename_i hbf
        have hto : ¬ slice.val[i].to = start := fun h => hbf (hb.mpr h)
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac,
          by rw [← hinv]; simp [incomingErrors, hto]⟩, by scalar_tac⟩
    · rename_i hge
      rw [List.drop_eq_nil_of_le (by scalar_tac)] at hinv
      simp only [bind_ok]
      rw [← hinv]
      simp [incomingErrors]
  · exact ⟨rfl, Nat.zero_le _, by simp, by simp⟩

/-- `push_edges_out_of_exit` は、終端から出る辺を、並びの順に1本1件で末尾に足す。 -/
theorem push_edges_out_of_exit_spec (m : StringModel) (edges : Slice Edge) (exit : NodeId)
    (errors : alloc.vec.Vec PipelineError) (hlen : errors.length + edges.length ≤ Usize.max) :
    push_edges_out_of_exit edges exit errors ⦃ r => r.val = errors.val ++ outgoingErrors edges.val exit ⦄ := by
  unfold push_edges_out_of_exit SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter
    push_edges_out_of_exit_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter Edge × alloc.vec.Vec PipelineError) => edges.length - x.1.i)
    (fun x => x.1.slice = edges ∧ x.1.i ≤ edges.length ∧ x.2.length ≤ errors.length + x.1.i ∧
      x.2.val ++ outgoingErrors (edges.val.drop x.1.i) exit = errors.val ++ outgoingErrors edges.val exit)
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨hs, hi, hacc, hinv⟩
    dsimp only at hs hi hacc hinv
    subst hs
    unfold push_edges_out_of_exit_loop.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt', outgoingErrors, List.filter_cons] at hinv
      simp only [bind_ok, Edge.impl.from, NodeId.Insts.CoreCmpPartialEqNodeId.eq]
      apply WP.spec_bind (m.eq_spec _ _)
      intro b hb
      split
      · rename_i hbt
        have hfrom : slice.val[i].from = exit := hb.mp hbt
        simp only [clone_edge m, bind_ok]
        apply WP.spec_bind (alloc.vec.Vec.push_spec acc _ (by scalar_tac))
        intro acc1 hacc1
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac,
          by rw [hacc1, ← hinv]; simp [outgoingErrors, hfrom]; rfl⟩, by scalar_tac⟩
      · rename_i hbf
        have hfrom : ¬ slice.val[i].from = exit := fun h => hbf (hb.mpr h)
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac,
          by rw [← hinv]; simp [outgoingErrors, hfrom]⟩, by scalar_tac⟩
    · rename_i hge
      rw [List.drop_eq_nil_of_le (by scalar_tac)] at hinv
      simp only [bind_ok]
      rw [← hinv]
      simp [outgoingErrors]
  · exact ⟨rfl, Nat.zero_le _, by simp, by simp⟩

/-! ## 連結 -/

/-- `Vec` を消費する反復の1歩。 -/
private theorem next_spec {T : Type} (iter : alloc.vec.into_iter.IntoIter T) :
    alloc.vec.into_iter.IteratorIntoIter.next iter ⦃ r =>
      match r.1 with
      | none => alloc.vec.Vec.val iter = []
      | some x => alloc.vec.Vec.val iter = x :: alloc.vec.Vec.val r.2 ⦄ := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all

/-- `append` は、渡された理由を、順序を保って末尾に足す。 -/
theorem append_spec (reasons errors : alloc.vec.Vec PipelineError)
    (hlen : errors.length + reasons.length ≤ Usize.max) :
    append reasons errors ⦃ r => r.val = errors.val ++ reasons.val ⦄ := by
  unfold append
  apply WP.spec_bind (Pₘ := fun iter => reasons = iter) ((WP.spec_ok _).mpr rfl)
  rintro _ rfl
  unfold append_loop
  apply loop.spec_decr_nat
    (fun (x : alloc.vec.into_iter.IntoIter PipelineError × alloc.vec.Vec PipelineError) =>
      (alloc.vec.Vec.val x.1).length)
    (fun x => x.2.val ++ alloc.vec.Vec.val x.1 = errors.val ++ reasons.val)
  · rintro ⟨iter, acc⟩ hinv
    dsimp only at hinv
    unfold append_loop.body
    apply WP.spec_bind (next_spec iter)
    rintro ⟨_ | reason, rest⟩ hnext <;> dsimp only at hnext ⊢ <;> rw [hnext] at hinv
    · simpa using hinv
    · have hsize := congrArg List.length hinv
      simp only [List.length_append, List.length_cons] at hsize
      apply WP.spec_bind (alloc.vec.Vec.push_spec acc reason (by scalar_tac))
      intro acc1 hacc1
      simpa [hacc1, hnext] using hinv
  · rfl

/-- `Pipeline::new` の中のループは、Graph の理由を、順序を保って末尾に足す。 -/
theorem new_loop_spec (reasons : alloc.vec.Vec GraphError) (errors : alloc.vec.Vec PipelineError)
    (hlen : errors.length + reasons.length ≤ Usize.max) :
    Pipeline.new_loop reasons errors ⦃ r => r.val = errors.val ++ reasons.val.map .Graph ⦄ := by
  unfold Pipeline.new_loop
  apply loop.spec_decr_nat
    (fun (x : alloc.vec.into_iter.IntoIter GraphError × alloc.vec.Vec PipelineError) => (alloc.vec.Vec.val x.1).length)
    (fun x => x.2.val ++ (alloc.vec.Vec.val x.1).map .Graph = errors.val ++ reasons.val.map .Graph)
  · rintro ⟨iter, acc⟩ hinv
    dsimp only at hinv
    unfold Pipeline.new_loop.body
    apply WP.spec_bind (next_spec iter)
    rintro ⟨_ | reason, rest⟩ hnext <;> dsimp only at hnext ⊢ <;> rw [hnext] at hinv
    · simpa using hinv
    · have hsize := congrArg List.length hinv
      simp only [List.length_append, List.length_map, List.length_cons] at hsize
      apply WP.spec_bind (alloc.vec.Vec.push_spec acc (.Graph reason) (by scalar_tac))
      intro acc1 hacc1
      simpa [hacc1, hnext] using hinv
  · rfl

/-! ## 理由の数の上限 -/

private theorem length_duplicateErrors_le (l : List Node) : ∀ seen, (duplicateErrors seen l).length ≤ l.length := by
  induction l with
  | nil => intro seen; exact Nat.le_refl _
  | cons n l ih =>
    intro seen
    have := ih (seen ++ [n])
    rw [duplicateErrors, List.length_append, List.length_cons]
    split <;> simp <;> omega

/-- Graph の理由は、node の数と、辺の数の2倍の和を超えない。 -/
theorem length_graphErrors_le (nodes : List Node) (edges : List Edge) :
    (graphErrors nodes edges).length ≤ nodes.length + 2 * edges.length := by
  have hends : (edges.flatMap (endErrors nodes)).length ≤ 2 * edges.length := by
    induction edges with
    | nil => simp
    | cons e edges ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, endErrors]
      split <;> split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  have := length_duplicateErrors_le nodes []
  rw [graphErrors, List.length_append]
  omega

/-! ## 到達性 -/

/-- その id の node がある。 -/
def IsNode (nodes : List Node) (id : NodeId) : Prop := ∃ n ∈ nodes, n.id = id

/-- 行き先の node がある辺を1本たどる。 -/
def Follows (nodes : List Node) (edges : List Edge) (a b : NodeId) : Prop :=
  (∃ e ∈ edges, e.from = a ∧ e.to = b) ∧ IsNode nodes b

/-- 辺を0本以上たどって着ける。 -/
def Reaches (nodes : List Node) (edges : List Edge) : NodeId → NodeId → Prop :=
  Relation.ReflTransGen (Follows nodes edges)

/-- 着いた id の並びについて、探索の間ずっと成り立つこと。 -/
structure Sound (nodes : List Node) (edges : List Edge) (start : NodeId) (reached : List NodeId) : Prop where
  nodup : reached.Nodup
  isNode : ∀ id ∈ reached, IsNode nodes id
  reaches : ∀ id ∈ reached, Reaches nodes edges start id
  start_mem : start ∈ reached

/-- 着いた id は node の数を超えない。停止性と、`push` があふれないことの根拠。 -/
theorem Sound.length_le {nodes edges start reached} (h : Sound nodes edges start reached) :
    reached.length ≤ nodes.length := by
  have hsub : reached ⊆ nodes.map (·.id) := fun id hid => by
    obtain ⟨n, hn, rfl⟩ := h.isNode id hid
    exact List.mem_map_of_mem hn
  simpa using (List.subperm_of_subset h.nodup hsub).length_le

/-- 着いた id から辺を1本たどった先は、足してよい。 -/
theorem Sound.push {nodes edges start reached a b} (h : Sound nodes edges start reached) (ha : a ∈ reached)
    (hf : Follows nodes edges a b) (hb : b ∉ reached) : Sound nodes edges start (reached ++ [b]) where
  nodup := by
    rw [List.nodup_append]
    refine ⟨h.nodup, by simp, ?_⟩
    rintro x hx y hy rfl
    exact hb (by simpa using (List.mem_singleton.mp hy) ▸ hx)
  isNode := by
    intro id hid
    rcases List.mem_append.mp hid with hid | hid
    · exact h.isNode id hid
    · rw [List.mem_singleton.mp hid]; exact hf.2
  reaches := by
    intro id hid
    rcases List.mem_append.mp hid with hid | hid
    · exact h.reaches id hid
    · rw [List.mem_singleton.mp hid]; exact (h.reaches a ha).tail hf
  start_mem := List.mem_append_left _ h.start_mem

theorem occurrencesOf_pos (nodes : List Node) (id : NodeId) : 0 < occurrencesOf nodes id ↔ IsNode nodes id := by
  simp [occurrencesOf, IsNode, List.countP_pos_iff]

/-- `contains` は、並びにその id があるときだけ真を返す。 -/
theorem contains_spec (m : StringModel) (ids : Slice NodeId) (id : NodeId) :
    contains ids id ⦃ r => r = true ↔ id ∈ ids.val ⦄ := by
  unfold contains SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter contains_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter NodeId) => ids.length - x.i)
    (fun x => x.slice = ids ∧ x.i ≤ ids.length ∧ id ∉ ids.val.take x.i)
  · rintro ⟨slice, i⟩ ⟨hslice, hi, hnot⟩
    dsimp only at hslice hi hnot
    subst hslice
    unfold contains_loop.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      simp only [bind_ok, NodeId.Insts.CoreCmpPartialEqNodeId.eq]
      apply WP.spec_bind (m.eq_spec _ _)
      intro b hb
      split
      · rename_i hbt
        simp only [WP.spec_ok, true_iff]
        have : slice.val[i] = id := hb.mp hbt
        exact this ▸ List.getElem_mem hlt'
      · rename_i hbf
        have hne : ¬ slice.val[i] = id := fun h => hbf (hb.mpr h)
        simp only [WP.spec_ok]
        refine ⟨⟨trivial, by scalar_tac, ?_⟩, by scalar_tac⟩
        rw [← List.take_append_getElem hlt', List.mem_append, List.mem_singleton]
        rintro (h | h)
        · exact hnot h
        · exact hne h.symm
    · rename_i hge
      have : slice.val.take i = slice.val := List.take_of_length_le (by scalar_tac)
      rw [this] at hnot
      simpa using hnot
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

/-- 内側のループ: 今の node から出る辺を全部調べる。 -/
theorem inner_spec (m : StringModel) (nodes : Slice Node) (edges : Slice Edge) (start : NodeId)
    (reached0 : alloc.vec.Vec NodeId) (index : Std.Usize) (hindex : index.val < reached0.val.length)
    (h0 : Sound nodes.val edges.val start reached0.val) :
    reachable_ids_loop0_loop0 ⟨edges, 0⟩ nodes reached0 index ⦃ r =>
      Sound nodes.val edges.val start r.val ∧ reached0.val <+: r.val ∧
      ∀ b, Follows nodes.val edges.val reached0.val[index.val] b → b ∈ r.val ⦄ := by
  unfold reachable_ids_loop0_loop0
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter Edge × alloc.vec.Vec NodeId) => edges.length - x.1.i)
    (fun x => x.1.slice = edges ∧ x.1.i ≤ edges.length ∧ Sound nodes.val edges.val start x.2.val ∧
      reached0.val <+: x.2.val ∧
      ∀ e ∈ edges.val.take x.1.i, e.from = reached0.val[index.val] → IsNode nodes.val e.to → e.to ∈ x.2.val)
  · rintro ⟨⟨slice, i⟩, reached⟩ ⟨hslice, hi, hsound, hpre, hdone⟩
    dsimp only at hslice hi hsound hpre hdone
    subst hslice
    unfold reachable_ids_loop0_loop0.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    have hlen : index.val < reached.val.length := lt_of_lt_of_le hindex hpre.length_le
    have hcur : reached.val[index.val] = reached0.val[index.val] := (hpre.getElem hindex).symm
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      have next : ∀ r : List NodeId, reached.val ⊆ r →
          (slice.val[i].from = reached0.val[index.val] → IsNode nodes.val slice.val[i].to → slice.val[i].to ∈ r) →
          ∀ e ∈ slice.val.take (i + 1), e.from = reached0.val[index.val] → IsNode nodes.val e.to → e.to ∈ r := by
        intro r hr hthis e he
        rw [← List.take_append_getElem hlt', List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact fun h1 h2 => hr (hdone e he h1 h2)
        · exact hthis
      simp only [bind_ok, Edge.impl.from, Edge.impl.to, alloc.vec.Vec.index_slice_index]
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec reached index hlen)
      rintro cur rfl
      simp only [NodeId.Insts.CoreCmpPartialEqNodeId.eq]
      apply WP.spec_bind (m.eq_spec _ _)
      intro b hb
      split
      · rename_i hbt
        have hfrom : slice.val[i].from = reached.val[index.val] := hb.mp hbt
        apply WP.spec_bind (occurrences_spec m nodes _)
        intro k hk
        replace hk : k.val = occurrencesOf nodes.val slice.val[i].to := hk
        split
        · rename_i hpos
          have hnode : IsNode nodes.val slice.val[i].to := (occurrencesOf_pos _ _).mp (by rw [← hk]; scalar_tac)
          have hderef : (alloc.vec.Vec.deref reached).val = reached.val := by
            simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
          apply WP.spec_bind (contains_spec m _ _)
          intro c hc
          rw [hderef] at hc
          split
          · rename_i hct
            simp only [WP.spec_ok]
            exact ⟨⟨trivial, by scalar_tac, hsound, hpre, next _ (fun _ h => h) fun _ _ => hc.mp hct⟩, by scalar_tac⟩
          · rename_i hcf
            have hpush := hsound.push (List.getElem_mem hlen)
              ⟨⟨_, List.getElem_mem hlt', hfrom, rfl⟩, hnode⟩ (fun h => hcf (hc.mpr h))
            have hle := hpush.length_le
            have hmax := nodes.property
            simp only [List.length_append, List.length_singleton] at hle
            simp only [clone_id m, bind_ok]
            step as ⟨ reached1, hreached1 ⟩
            rw [hreached1]
            exact ⟨by scalar_tac, hpush, hpre.trans (List.prefix_append _ _),
              next _ (fun _ h => List.mem_append_left _ h)
                fun _ _ => List.mem_append_right _ (List.mem_singleton.mpr rfl),
              by scalar_tac⟩
        · rename_i hzero
          simp only [WP.spec_ok]
          refine ⟨⟨trivial, by scalar_tac, hsound, hpre, next _ (fun _ h => h) fun _ hn => ?_⟩, by scalar_tac⟩
          exact absurd ((occurrencesOf_pos _ _).mpr hn) (by rw [← hk]; scalar_tac)
      · rename_i hbf
        simp only [WP.spec_ok]
        refine ⟨⟨trivial, by scalar_tac, hsound, hpre, next _ (fun _ h => h) fun hf _ => ?_⟩, by scalar_tac⟩
        exact absurd (hb.mpr (hf.trans hcur.symm)) hbf
    · rename_i hge
      have hall : slice.val.take i = slice.val := List.take_of_length_le (by scalar_tac)
      rw [hall] at hdone
      simp only [bind_ok]
      refine (WP.spec_ok _).mpr ⟨hsound, hpre, ?_⟩
      rintro b ⟨⟨e, he, hf, rfl⟩, hn⟩
      exact hdone e he hf hn
  · exact ⟨rfl, Nat.zero_le _, h0, List.prefix_rfl, by simp⟩

/-- `reachable_ids` は閉路があっても終わり、着いた id はちょうど、開始から辺をたどって着ける id になる。 -/
theorem reachable_ids_spec (m : StringModel) (nodes : Slice Node) (edges : Slice Edge) (start : NodeId)
    (hstart : IsNode nodes.val start) :
    reachable_ids nodes edges start ⦃ r => ∀ id, id ∈ r.val ↔ Reaches nodes.val edges.val start id ⦄ := by
  unfold reachable_ids
  simp only [clone_id m, bind_ok]
  step as ⟨ reached0, hreached0 ⟩
  have h0 : Sound nodes.val edges.val start reached0.val := by
    rw [hreached0]
    refine ⟨by simp, ?_, ?_, by simp⟩ <;> intro id hid <;> obtain rfl : id = start := by simpa using hid
    · exact hstart
    · exact .refl
  unfold reachable_ids_loop0
  apply loop.spec_decr_nat (fun (x : alloc.vec.Vec NodeId × Std.Usize) => nodes.length - x.2.val)
    (fun x => Sound nodes.val edges.val start x.1.val ∧ x.2.val ≤ x.1.val.length ∧
      ∀ a ∈ x.1.val.take x.2.val, ∀ b, Follows nodes.val edges.val a b → b ∈ x.1.val)
  · rintro ⟨reached, index⟩ ⟨hsound, hi, hclosed⟩
    dsimp only at hsound hi hclosed
    unfold reachable_ids_loop0.body
    have hle := hsound.length_le
    have hmax := nodes.property
    dsimp only
    split
    · rename_i hlt
      have hlt' : index.val < reached.val.length := by scalar_tac
      simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok]
      apply WP.spec_bind (inner_spec m nodes edges start reached index hlt' hsound)
      rintro reached1 ⟨hsound1, hpre, hcur⟩
      step as ⟨ index1, hindex1 ⟩
      have hle1 := hpre.length_le
      refine ⟨hsound1, by scalar_tac, ?_, by scalar_tac⟩
      intro a ha b hab
      have htake : reached1.val.take index1.val = reached.val.take index.val ++ [reached.val[index.val]] := by
        rw [hindex1, List.take_append_getElem hlt']
        obtain ⟨t, ht⟩ := hpre
        rw [← ht, List.take_append_of_le_length (by scalar_tac)]
      rw [htake, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact hpre.subset (hclosed a ha b hab)
      · exact hcur b hab
    · rename_i hge
      have hall : reached.val.take index.val = reached.val := List.take_of_length_le (by scalar_tac)
      rw [hall] at hclosed
      simp only [WP.spec_ok]
      intro id
      refine ⟨hsound.reaches id, fun h => ?_⟩
      induction h with
      | refl => exact hsound.start_mem
      | tail _ hstep ih => exact hclosed _ ih _ hstep
  · exact ⟨h0, Nat.zero_le _, by simp⟩

/-! ## 着けない node の理由と、理由の全体 -/

open Classical in
/-- モデルの `unreachableErrors`。並びの要素ごとに数えるので、同じ id の node が2つあれば2件になる。 -/
noncomputable def unreachableErrors (nodes : List Node) (edges : List Edge) (start : NodeId) : List PipelineError :=
  (nodes.filter fun n => decide (¬ Reaches nodes edges start n.id)).map fun n => .UnreachableNode n.id

/-- 開始を起点にする理由。開始が1つに決まらなければ調べない。 -/
noncomputable def startFlow (utf8 : NodeId → Slice Std.U8) (nodes : List Node) (edges : List Edge) :
    List PipelineError :=
  match startNodes utf8 nodes with
  | [s] => unreachableErrors nodes edges s.id ++ incomingErrors edges s.id
  | _ => []

/-- 終端を起点にする理由。終端が1つに決まらなければ調べない。 -/
noncomputable def exitFlow (utf8 : NodeId → Slice Std.U8) (nodes : List Node) (edges : List Edge) :
    List PipelineError :=
  match exitNodes utf8 nodes with
  | [x] => outgoingErrors edges x.id
  | _ => []

/-- モデルの `pipelineErrors`。Graph の誤りを先頭に置く。 -/
noncomputable def pipelineErrors (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) : List PipelineError :=
  (graphErrors nodes.val edges.val).map .Graph ++
    startErrors utf8 (alloc.vec.Vec.deref nodes) ++ exitErrors utf8 (alloc.vec.Vec.deref nodes) ++
    startFlow utf8 nodes.val edges.val ++ exitFlow utf8 nodes.val edges.val

/-- 理由の並びの長さが `usize` に収まる。Graph の理由が node + 辺 × 2、流れの理由が node + 辺 × 2、開始と終端が2。 -/
def Fits (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) : Prop :=
  2 * nodes.length + 4 * edges.length + 2 ≤ Usize.max

/-- 返る理由の並び。作れたときは空。 -/
def reasons : core.result.Result Pipeline (alloc.vec.Vec PipelineError) → List PipelineError
  | .Ok _ => []
  | .Err errors => errors.val

/-- `Vec` をスライスとして読んでも、並びは変わらない。 -/
private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

open Classical in
/-- `push_unreachable_nodes` は、開始から着けない node を、並びの順に1つ1件で末尾に足す。 -/
theorem push_unreachable_nodes_spec (m : StringModel) (nodes : Slice Node) (edges : Slice Edge) (start : NodeId)
    (errors : alloc.vec.Vec PipelineError) (hstart : IsNode nodes.val start)
    (hlen : errors.length + nodes.length ≤ Usize.max) :
    push_unreachable_nodes nodes edges start errors ⦃ r =>
      r.val = errors.val ++ unreachableErrors nodes.val edges.val start ⦄ := by
  unfold push_unreachable_nodes
  apply WP.spec_bind (reachable_ids_spec m nodes edges start hstart)
  intro reached hreached
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter push_unreachable_nodes_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter Node × alloc.vec.Vec PipelineError) => nodes.length - x.1.i)
    (fun x => x.1.slice = nodes ∧ x.1.i ≤ nodes.length ∧ x.2.length ≤ errors.length + x.1.i ∧
      x.2.val ++ ((nodes.val.drop x.1.i).filter fun n => decide (¬ Reaches nodes.val edges.val start n.id)).map
        (fun n => .UnreachableNode n.id) = errors.val ++ unreachableErrors nodes.val edges.val start)
  · rintro ⟨⟨slice, i⟩, acc⟩ ⟨hs, hi, hacc, hinv⟩
    dsimp only at hs hi hacc hinv
    subst hs
    unfold push_unreachable_nodes_loop.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      rw [List.drop_eq_getElem_cons hlt', List.filter_cons] at hinv
      simp only [bind_ok, Node.impl.id]
      apply WP.spec_bind (contains_spec m _ _)
      intro b hb
      rw [deref_val, hreached] at hb
      split
      · rename_i hbt
        have hreach : Reaches slice.val edges.val start slice.val[i].id := hb.mp hbt
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac, by rw [← hinv]; simp [hreach]⟩, by scalar_tac⟩
      · rename_i hbf
        have hreach : ¬ Reaches slice.val edges.val start slice.val[i].id := fun h => hbf (hb.mpr h)
        simp only [clone_id m, bind_ok]
        apply WP.spec_bind (alloc.vec.Vec.push_spec acc _ (by scalar_tac))
        intro acc1 hacc1
        exact (WP.spec_ok _).mpr ⟨⟨rfl, by scalar_tac, by scalar_tac,
          by rw [hacc1, ← hinv]; simp [hreach]; rfl⟩, by scalar_tac⟩
    · rename_i hge
      rw [List.drop_eq_nil_of_le (by scalar_tac)] at hinv
      simp only [bind_ok]
      rw [← hinv]
      simp
  · exact ⟨rfl, Nat.zero_le _, by simp, by simp [unreachableErrors]⟩

/-! ## `Pipeline::new` 全体 -/

private theorem length_unreachableErrors_le (nodes : List Node) (edges : List Edge) (start : NodeId) :
    (unreachableErrors nodes edges start).length ≤ nodes.length := by
  rw [unreachableErrors, List.length_map]
  exact List.length_filter_le _ _

private theorem length_incomingErrors_le (edges : List Edge) (start : NodeId) :
    (incomingErrors edges start).length ≤ edges.length := by
  rw [incomingErrors, List.length_map]
  exact List.length_filter_le _ _

private theorem length_outgoingErrors_le (edges : List Edge) (exit : NodeId) :
    (outgoingErrors edges exit).length ≤ edges.length := by
  rw [outgoingErrors, List.length_map]
  exact List.length_filter_le _ _

/-- 開始か終端を選んだ結果に入っている理由。 -/
private def picked : core.result.Result Std.Usize PipelineError → List PipelineError
  | .Ok _ => []
  | .Err error => [error]

/-- 開始か終端を選べなかった理由があれば、末尾に足す。 -/
private theorem push_picked_spec (r : core.result.Result Std.Usize PipelineError) (errors : alloc.vec.Vec PipelineError)
    (hlen : errors.length < Usize.max) :
    (match r with
      | .Ok _ => ok errors
      | .Err error => alloc.vec.Vec.push errors error) ⦃ r' => r'.val = errors.val ++ picked r ⦄ := by
  cases r
  · simp [picked]
  · exact alloc.vec.Vec.push_spec _ _ hlen

/-- `Err` を返す葉に共通の終わり方。流れの理由を末尾に足すと、全部の理由が並ぶ。 -/
private theorem reject_spec {P : Pipeline → Prop} {all : List PipelineError} (flow errors : alloc.vec.Vec PipelineError)
    (hall : errors.val ++ flow.val = all) (hne : all ≠ []) (hlen : all.length ≤ Usize.max) :
    Aeneas.Std.bind (append flow errors) (fun errors1 => ok (.Err errors1)) ⦃ r =>
      reasons r = all ∧
      match r with
      | .Ok p => P p
      | .Err errors => errors.val ≠ [] ⦄ := by
  subst hall
  apply WP.spec_bind (append_spec flow errors (by simpa using hlen))
  intro errors1 herrors1
  exact (WP.spec_ok _).mpr ⟨herrors1, fun hnil => hne (herrors1.symm.trans hnil)⟩

/-- `Pipeline::new` は panic しない。返る理由は `pipelineErrors` と順序も含めて一致する。作れたときは、渡された並びのままの
Graph と、ただ1つの開始と終端の位置を持つ。 -/
theorem new_spec (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges) :
    Pipeline.new nodes edges ⦃ r =>
      reasons r = pipelineErrors utf8 nodes edges ∧
      match r with
      | .Ok p => p.graph = { nodes, edges } ∧
          (∃ hs : p.start.val < nodes.val.length, startNodes utf8 nodes.val = [nodes.val[p.start.val]]) ∧
          (∃ hx : p.exit.val < nodes.val.length, exitNodes utf8 nodes.val = [nodes.val[p.exit.val]])
      | .Err errors => errors.val ≠ [] ⦄ := by
  have hn := deref_val nodes
  have he := deref_val edges
  unfold Fits at hfits
  unfold Pipeline.new
  simp only [Node.impl.id, bind_ok, alloc.vec.Vec.index_slice_index]
  apply WP.spec_bind (find_start_node_spec m h _)
  intro start hstart
  apply WP.spec_bind (find_exit_node_spec m h _)
  intro exit hexit
  simp only [hn] at hstart hexit
  have hstarts : startErrors utf8 (alloc.vec.Vec.deref nodes) = picked start := by
    cases start with
    | Ok p => obtain ⟨hp, hs⟩ := hstart; simp [startErrors, picked, hn, hs]
    | Err error => exact hstart.2
  have hexits : exitErrors utf8 (alloc.vec.Vec.deref nodes) = picked exit := by
    cases exit with
    | Ok p => obtain ⟨hp, hx⟩ := hexit; simp [exitErrors, picked, hn, hx]
    | Err error => exact hexit.2
  -- 開始を起点にする理由
  apply WP.spec_bind (Pₘ := fun flow : alloc.vec.Vec PipelineError =>
    flow.val = startFlow utf8 nodes.val edges.val ∧ flow.length ≤ nodes.length + edges.length)
  · cases start with
    | Ok p =>
      obtain ⟨hp, hs⟩ := hstart
      have hunreachable := length_unreachableErrors_le nodes.val edges.val nodes.val[p.val].id
      have hincoming := length_incomingErrors_le edges.val nodes.val[p.val].id
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec nodes p hp)
      rintro _ rfl
      apply WP.spec_bind (push_unreachable_nodes_spec m _ _ _ _
        ⟨nodes.val[p.val], by rw [hn]; exact List.getElem_mem hp, rfl⟩
        (by simp only [alloc.vec.Vec.from_val, alloc.vec.Vec.length, Slice.length, hn]; scalar_tac))
      intro flow hflow
      rw [hn, he, alloc.vec.Vec.from_val, List.nil_append] at hflow
      apply WP.spec_mono (push_edges_into_start_spec m _ _ _
        (by simp only [alloc.vec.Vec.length, Slice.length, he, hflow]; scalar_tac))
      intro flow1 hflow1
      rw [he, hflow] at hflow1
      refine ⟨by rw [hflow1, startFlow, hs], ?_⟩
      rw [alloc.vec.Vec.length, hflow1, List.length_append]
      scalar_tac
    | Err error =>
      have : startFlow utf8 nodes.val edges.val = [] := by unfold startFlow; split <;> simp_all
      simp [this]
  rintro flow ⟨hflow, hflowLen⟩
  -- 終端を起点にする理由
  apply WP.spec_bind (Pₘ := fun flow1 : alloc.vec.Vec PipelineError =>
    flow1.val = startFlow utf8 nodes.val edges.val ++ exitFlow utf8 nodes.val edges.val ∧
      flow1.length ≤ nodes.length + 2 * edges.length)
  · cases exit with
    | Ok p =>
      obtain ⟨hp, hx⟩ := hexit
      have houtgoing := length_outgoingErrors_le edges.val nodes.val[p.val].id
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec nodes p hp)
      rintro _ rfl
      apply WP.spec_mono (push_edges_out_of_exit_spec m _ _ _
        (by simp only [alloc.vec.Vec.length, Slice.length, he]; scalar_tac))
      intro flow1 hflow1
      rw [he] at hflow1
      refine ⟨by rw [hflow1, hflow, exitFlow, hx], ?_⟩
      rw [alloc.vec.Vec.length, hflow1, List.length_append]
      scalar_tac
    | Err error =>
      have : exitFlow utf8 nodes.val edges.val = [] := by unfold exitFlow; split <;> simp_all
      simp only [WP.spec_ok, this, hflow, List.append_nil, true_and]
      scalar_tac
  rintro flow1 ⟨hflow1, hflow1Len⟩
  apply WP.spec_bind (graph.new_spec m nodes edges (by unfold graph.Fits; scalar_tac))
  rintro r ⟨hr, hgraph⟩
  -- 全部の理由と、その数の上限
  have hgraphLen := length_graphErrors_le nodes.val edges.val
  have hpicked : ∀ r, (picked r).length ≤ 1 := by rintro (_ | _) <;> simp [picked]
  have hall : pipelineErrors utf8 nodes edges =
      (graph.reasons r).map .Graph ++ picked start ++ picked exit ++ flow1.val := by
    rw [pipelineErrors, hr, hstarts, hexits, hflow1, List.append_assoc _ (startFlow _ _ _)]
  have hallLen : (pipelineErrors utf8 nodes edges).length ≤ Usize.max := by
    have := hpicked start
    have := hpicked exit
    simp only [hall, hr, List.length_append, List.length_map]
    scalar_tac
  rw [hall] at hallLen ⊢
  rw [← hr] at hgraphLen
  cases r with
  | Ok g =>
    cases start with
    | Ok s =>
      cases exit with
      | Ok x =>
        unfold alloc.vec.Vec.is_empty
        simp only [bind_ok]
        split
        · rename_i hempty
          have hnil : flow1.val = [] := List.eq_nil_of_length_eq_zero (by simpa using hempty)
          exact (WP.spec_ok _).mpr ⟨by simp [reasons, graph.reasons, picked, hnil], hgraph, hstart, hexit⟩
        · rename_i hsome
          exact reject_spec _ _ (by simp [graph.reasons, picked])
            (by simpa [graph.reasons, picked] using hsome) hallLen
      | Err error =>
        apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
        intro errors herrors
        exact reject_spec _ _ (by simp [herrors, graph.reasons, picked]) (by simp [picked]) hallLen
    | Err error =>
      apply WP.spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; scalar_tac))
      intro errors herrors
      apply WP.spec_bind (push_picked_spec exit errors (by simp [herrors]; scalar_tac))
      intro errors1 herrors1
      exact reject_spec _ _ (by simp [herrors1, herrors, graph.reasons, picked]) (by simp [picked]) hallLen
  | Err errors =>
    have := hpicked start
    change errors.val ≠ [] at hgraph
    change errors.val.length ≤ _ at hgraphLen
    apply WP.spec_bind (Pₘ := fun iter => errors = iter) ((WP.spec_ok _).mpr rfl)
    rintro _ rfl
    apply WP.spec_bind (new_loop_spec _ _ (by simp))
    intro errors1 herrors1
    apply WP.spec_bind (push_picked_spec start errors1 (by simp [herrors1]; scalar_tac))
    intro errors2 herrors2
    apply WP.spec_bind (push_picked_spec exit errors2 (by simp [herrors2, herrors1]; scalar_tac))
    intro errors3 herrors3
    exact reject_spec _ _ (by simp [herrors3, herrors2, herrors1, graph.reasons])
      (by simp [graph.reasons, hgraph]) hallLen

/-! ## `start` と `exit` -/

/-- 位置が範囲内なら、`start` は panic せず、その位置の node を返す。 -/
theorem start_spec (p : Pipeline) (hs : p.start.val < p.graph.nodes.val.length) :
    Pipeline.impl.start p ⦃ n => n = p.graph.nodes.val[p.start.val] ⦄ := by
  unfold Pipeline.impl.start Graph.impl.nodes
  simp only [bind_ok]
  apply WP.spec_mono (Slice.index_usize_spec _ _ (by simpa [Slice.length, deref_val] using hs))
  rintro n rfl
  exact List.getElem_of_eq (deref_val _) _

/-- 位置が範囲内なら、`exit` は panic せず、その位置の node を返す。 -/
theorem exit_spec (p : Pipeline) (hx : p.exit.val < p.graph.nodes.val.length) :
    Pipeline.impl.exit p ⦃ n => n = p.graph.nodes.val[p.exit.val] ⦄ := by
  unfold Pipeline.impl.exit Graph.impl.nodes
  simp only [bind_ok]
  apply WP.spec_mono (Slice.index_usize_spec _ _ (by simpa [Slice.length, deref_val] using hx))
  rintro n rfl
  exact List.getElem_of_eq (deref_val _) _

/-- `Pipeline::new` が作った Pipeline では、`start` は panic せず、ただ1つの開始の node を返す。 -/
theorem new_start (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges) :
    Pipeline.new nodes edges ⦃ r => ∀ p, r = .Ok p →
      Pipeline.impl.start p ⦃ n => startNodes utf8 nodes.val = [n] ⦄ ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨-, hok⟩ p rfl
  obtain ⟨hgraph, ⟨hs, hstart⟩, -⟩ := hok
  apply WP.spec_mono (start_spec p (by rw [hgraph]; exact hs))
  rintro n rfl
  simp only [hgraph]
  exact hstart

-- [lean->req~attractor-handler-exit-node-by-id~1]
/-- `Pipeline::new` が作った Pipeline では、`exit` は panic せず、ただ1つの終端の node を返す。 -/
theorem new_exit (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges) :
    Pipeline.new nodes edges ⦃ r => ∀ p, r = .Ok p →
      Pipeline.impl.exit p ⦃ n => exitNodes utf8 nodes.val = [n] ⦄ ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨-, hok⟩ p rfl
  obtain ⟨hgraph, -, ⟨hx, hexit⟩⟩ := hok
  apply WP.spec_mono (exit_spec p (by rw [hgraph]; exact hx))
  rintro n rfl
  simp only [hgraph]
  exact hexit

/-! ## 不変条件 -/

/-- 理由が、渡された並びに実際にある。 -/
def Holds (utf8 : NodeId → Slice Std.U8) (nodes : List Node) (edges : List Edge) : PipelineError → Prop
  | .Graph error => graph.Holds nodes edges error
  | .MissingStart => ∀ n ∈ nodes, ¬ IsStart utf8 n
  | .MultipleStarts ids => 2 ≤ (startNodes utf8 nodes).length ∧ ids.val = (startNodes utf8 nodes).map Node.id
  | .MissingExit => ∀ n ∈ nodes, ¬ IsExit utf8 n
  | .MultipleExits ids => 2 ≤ (exitNodes utf8 nodes).length ∧ ids.val = (exitNodes utf8 nodes).map Node.id
  | .UnreachableNode id => ∃ s, startNodes utf8 nodes = [s] ∧ IsNode nodes id ∧ ¬ Reaches nodes edges s.id id
  | .StartHasIncoming e => ∃ s, startNodes utf8 nodes = [s] ∧ e ∈ edges ∧ e.to = s.id
  | .ExitHasOutgoing e => ∃ x, exitNodes utf8 nodes = [x] ∧ e ∈ edges ∧ e.from = x.id

/-- 規則 `start_node` の理由。 -/
def isStartRule : PipelineError → Bool
  | .MissingStart | .MultipleStarts _ => true
  | _ => false

/-- 規則 `terminal_node` の理由。 -/
def isExitRule : PipelineError → Bool
  | .MissingExit | .MultipleExits _ => true
  | _ => false

private theorem mem_startErrors (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) (error : PipelineError) :
    error ∈ startErrors utf8 nodes ↔ (error = .MissingStart ∧ ∀ n ∈ nodes.val, ¬ IsStart utf8 n) ∨
      ∃ ids, error = .MultipleStarts ids ∧ 2 ≤ (startNodes utf8 nodes.val).length ∧
        ids.val = (startNodes utf8 nodes.val).map Node.id := by
  have hnone : startNodes utf8 nodes.val = [] ↔ ∀ n ∈ nodes.val, ¬ IsStart utf8 n := by
    simp [startNodes, List.filter_eq_nil_iff]
  have hids : ∀ ids : alloc.vec.Vec NodeId, ids.val = (startNodes utf8 nodes.val).map Node.id ↔
      ids = startIds utf8 nodes := fun ids =>
    ⟨fun h => alloc.vec.Vec.ext _ _ (by rw [h, startIds, alloc.vec.Vec.from_val]),
      fun h => by rw [h, startIds, alloc.vec.Vec.from_val]⟩
  simp only [← hnone, hids, startErrors]
  rcases hs : startNodes utf8 nodes.val with _ | ⟨n, _ | ⟨n', rest⟩⟩ <;> simp

private theorem mem_exitErrors (utf8 : NodeId → Slice Std.U8) (nodes : Slice Node) (error : PipelineError) :
    error ∈ exitErrors utf8 nodes ↔ (error = .MissingExit ∧ ∀ n ∈ nodes.val, ¬ IsExit utf8 n) ∨
      ∃ ids, error = .MultipleExits ids ∧ 2 ≤ (exitNodes utf8 nodes.val).length ∧
        ids.val = (exitNodes utf8 nodes.val).map Node.id := by
  have hnone : exitNodes utf8 nodes.val = [] ↔ ∀ n ∈ nodes.val, ¬ IsExit utf8 n := by
    simp [exitNodes, List.filter_eq_nil_iff]
  have hids : ∀ ids : alloc.vec.Vec NodeId, ids.val = (exitNodes utf8 nodes.val).map Node.id ↔
      ids = exitIds utf8 nodes := fun ids =>
    ⟨fun h => alloc.vec.Vec.ext _ _ (by rw [h, exitIds, alloc.vec.Vec.from_val]),
      fun h => by rw [h, exitIds, alloc.vec.Vec.from_val]⟩
  simp only [← hnone, hids, exitErrors]
  rcases hs : exitNodes utf8 nodes.val with _ | ⟨n, _ | ⟨n', rest⟩⟩ <;> simp

private theorem mem_startFlow (utf8 : NodeId → Slice Std.U8) (nodes : List Node) (edges : List Edge)
    (error : PipelineError) : error ∈ startFlow utf8 nodes edges ↔ ∃ s, startNodes utf8 nodes = [s] ∧
      ((∃ n ∈ nodes, ¬ Reaches nodes edges s.id n.id ∧ .UnreachableNode n.id = error) ∨
        ∃ e ∈ edges, e.to = s.id ∧ .StartHasIncoming e = error) := by
  unfold startFlow
  split
  · rename_i s hs
    simp [hs, unreachableErrors, incomingErrors, and_assoc]
  · rename_i hnot
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨s, hs, -⟩
    exact hnot s hs

private theorem mem_exitFlow (utf8 : NodeId → Slice Std.U8) (nodes : List Node) (edges : List Edge)
    (error : PipelineError) : error ∈ exitFlow utf8 nodes edges ↔ ∃ x, exitNodes utf8 nodes = [x] ∧
      ∃ e ∈ edges, e.from = x.id ∧ .ExitHasOutgoing e = error := by
  unfold exitFlow
  split
  · rename_i x hx
    simp [hx, outgoingErrors, and_assoc]
  · rename_i hnot
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨x, hx, -⟩
    exact hnot x hx

/-- 挙げる理由は、並びに実際にある理由とちょうど一致する。 -/
private theorem mem_pipelineErrors (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (error : PipelineError) :
    error ∈ pipelineErrors utf8 nodes edges ↔ Holds utf8 nodes.val edges.val error := by
  simp only [pipelineErrors, List.mem_append, List.mem_map, mem_startErrors, mem_exitErrors, mem_startFlow,
    mem_exitFlow, deref_val]
  cases error <;> simp [Holds, mem_graphErrors, IsNode]
  case UnreachableNode id =>
    constructor
    · rintro ⟨s, hs, n, hn, hreach, rfl⟩
      exact ⟨s, hs, ⟨n, hn, rfl⟩, hreach⟩
    · rintro ⟨s, hs, ⟨n, hn, rfl⟩, hreach⟩
      exact ⟨s, hs, n, hn, hreach, rfl⟩

/-- 理由の件数は、5つの部分の件数の和になる。 -/
private theorem countP_pipelineErrors (f : PipelineError → Bool) (utf8 : NodeId → Slice Std.U8)
    (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) : (pipelineErrors utf8 nodes edges).countP f =
      ((graphErrors nodes.val edges.val).map .Graph).countP f +
      (startErrors utf8 (alloc.vec.Vec.deref nodes)).countP f + (exitErrors utf8 (alloc.vec.Vec.deref nodes)).countP f +
      (startFlow utf8 nodes.val edges.val).countP f + (exitFlow utf8 nodes.val edges.val).countP f := by
  simp only [pipelineErrors, List.countP_append]

private theorem count_graph (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge)
    (error : GraphError) : (pipelineErrors utf8 nodes edges).count (.Graph error) =
      (graphErrors nodes.val edges.val).count error := by
  have h1 : (startErrors utf8 (alloc.vec.Vec.deref nodes)).count (.Graph error) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_startErrors])
  have h2 : (exitErrors utf8 (alloc.vec.Vec.deref nodes)).count (.Graph error) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_exitErrors])
  have h3 : (startFlow utf8 nodes.val edges.val).count (.Graph error) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_startFlow])
  have h4 : (exitFlow utf8 nodes.val edges.val).count (.Graph error) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_exitFlow])
  have h0 := List.count_map_of_injective (graphErrors nodes.val edges.val) PipelineError.Graph
    (fun _ _ h => PipelineError.Graph.inj h) error
  simp only [List.count] at *
  rw [countP_pipelineErrors, h0, h1, h2, h3, h4]
  rfl

/-- 開始か終端を起点にする理由の件数は、その部分だけで決まる。 -/
private theorem count_flow (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge)
    (error : PipelineError) (h0 : ∀ e, error ≠ .Graph e) (h1 : isStartRule error = false)
    (h2 : isExitRule error = false) : (pipelineErrors utf8 nodes edges).count error =
      (startFlow utf8 nodes.val edges.val).count error + (exitFlow utf8 nodes.val edges.val).count error := by
  have hg : ((graphErrors nodes.val edges.val).map PipelineError.Graph).count error = 0 :=
    List.count_eq_zero.mpr (by simpa using fun e _ h => h0 e h.symm)
  have hs : (startErrors utf8 (alloc.vec.Vec.deref nodes)).count error = 0 :=
    List.count_eq_zero.mpr (by rw [mem_startErrors]; rintro (⟨rfl, -⟩ | ⟨_, rfl, -⟩) <;> cases h1)
  have hx : (exitErrors utf8 (alloc.vec.Vec.deref nodes)).count error = 0 :=
    List.count_eq_zero.mpr (by rw [mem_exitErrors]; rintro (⟨rfl, -⟩ | ⟨_, rfl, -⟩) <;> cases h2)
  simp only [List.count] at *
  rw [countP_pipelineErrors, hg, hs, hx]
  simp

/-- 条件に合う要素だけを残して数えると、合う要素は並びにある数、合わない要素は0になる。 -/
private theorem count_filter_map {T : Type} [DecidableEq T] (f : T → PipelineError) (hf : Function.Injective f)
    (keep : T → Bool) (l : List T) (x : T) :
    ((l.filter keep).map f).count (f x) = if keep x = true then l.count x else 0 := by
  rw [List.count_map_of_injective _ _ hf]
  split
  · rename_i h
    exact List.count_filter h
  · rename_i h
    exact List.count_eq_zero.mpr fun hmem => h (List.mem_filter.mp hmem).2

open Classical in
private theorem count_unreachable (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (id : NodeId) : (pipelineErrors utf8 nodes edges).count (.UnreachableNode id) =
      if ∃ s, startNodes utf8 nodes.val = [s] ∧ ¬ Reaches nodes.val edges.val s.id id
      then occurrencesOf nodes.val id else 0 := by
  have hexit : (exitFlow utf8 nodes.val edges.val).count (.UnreachableNode id) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_exitFlow])
  rw [count_flow _ _ _ _ (by simp) rfl rfl, hexit, Nat.add_zero]
  split
  · rename_i h
    obtain ⟨s, hs, hreach⟩ := h
    have hin : (incomingErrors edges.val s.id).count (.UnreachableNode id) = 0 :=
      List.count_eq_zero.mpr (by simp [incomingErrors])
    simp only [startFlow, hs]
    rw [List.count_append, hin, Nat.add_zero, unreachableErrors, List.count, List.countP_map, List.countP_filter,
      occurrencesOf]
    apply List.countP_congr
    intro n _
    by_cases hid : n.id = id
    · subst hid; simp [hreach]
    · simp [hid]
  · rename_i h
    refine List.count_eq_zero.mpr fun hmem => h ?_
    obtain ⟨s, hs, ⟨n, -, hreach, hid⟩ | ⟨e, -, -, he⟩⟩ := (mem_startFlow _ _ _ _).mp hmem
    · exact ⟨s, hs, PipelineError.UnreachableNode.inj hid ▸ hreach⟩
    · cases he

open Classical in
private theorem count_incoming (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (e : Edge) : (pipelineErrors utf8 nodes edges).count (.StartHasIncoming e) =
      if ∃ s, startNodes utf8 nodes.val = [s] ∧ e.to = s.id then edges.val.count e else 0 := by
  have hexit : (exitFlow utf8 nodes.val edges.val).count (.StartHasIncoming e) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_exitFlow])
  rw [count_flow _ _ _ _ (by simp) rfl rfl, hexit, Nat.add_zero]
  split
  · rename_i h
    obtain ⟨s, hs, hto⟩ := h
    have hun : (unreachableErrors nodes.val edges.val s.id).count (.StartHasIncoming e) = 0 :=
      List.count_eq_zero.mpr (by simp [unreachableErrors])
    simp only [startFlow, hs]
    rw [List.count_append, hun, Nat.zero_add, incomingErrors,
      count_filter_map _ (fun _ _ h => PipelineError.StartHasIncoming.inj h), ite_eq_left (by simpa using hto)]
  · rename_i h
    refine List.count_eq_zero.mpr fun hmem => h ?_
    obtain ⟨s, hs, ⟨n, -, -, hid⟩ | ⟨e', -, hto, he⟩⟩ := (mem_startFlow _ _ _ _).mp hmem
    · cases hid
    · exact ⟨s, hs, PipelineError.StartHasIncoming.inj he ▸ hto⟩

open Classical in
private theorem count_outgoing (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node)
    (edges : alloc.vec.Vec Edge) (e : Edge) : (pipelineErrors utf8 nodes edges).count (.ExitHasOutgoing e) =
      if ∃ x, exitNodes utf8 nodes.val = [x] ∧ e.from = x.id then edges.val.count e else 0 := by
  have hstart : (startFlow utf8 nodes.val edges.val).count (.ExitHasOutgoing e) = 0 :=
    List.count_eq_zero.mpr (by simp [mem_startFlow])
  rw [count_flow _ _ _ _ (by simp) rfl rfl, hstart, Nat.zero_add]
  split
  · rename_i h
    obtain ⟨x, hx, hfrom⟩ := h
    simp only [exitFlow, hx]
    rw [outgoingErrors, count_filter_map _ (fun _ _ h => PipelineError.ExitHasOutgoing.inj h),
      ite_eq_left (by simpa using hfrom)]
  · rename_i h
    refine List.count_eq_zero.mpr fun hmem => h ?_
    obtain ⟨x, hx, e', -, hfrom, he⟩ := (mem_exitFlow _ _ _ _).mp hmem
    exact ⟨x, hx, PipelineError.ExitHasOutgoing.inj he ▸ hfrom⟩

/-- 開始と終端の数の理由は、候補がちょうど1つなら0件、ほかでは1件。 -/
private theorem countP_ends (utf8 : NodeId → Slice Std.U8) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) :
    (pipelineErrors utf8 nodes edges).countP isStartRule =
      (if (startNodes utf8 nodes.val).length = 1 then 0 else 1) ∧
    (pipelineErrors utf8 nodes edges).countP isExitRule =
      (if (exitNodes utf8 nodes.val).length = 1 then 0 else 1) := by
  have hgraph : ∀ f : PipelineError → Bool, (∀ e, f (.Graph e) = false) →
      ((graphErrors nodes.val edges.val).map PipelineError.Graph).countP f = 0 := fun f hf =>
    List.countP_eq_zero.mpr (by simp [hf])
  have hstart : ∀ f : PipelineError → Bool, (∀ id, f (.UnreachableNode id) = false) →
      (∀ e, f (.StartHasIncoming e) = false) → (startFlow utf8 nodes.val edges.val).countP f = 0 := fun f h1 h2 =>
    List.countP_eq_zero.mpr fun error hmem => by
      obtain ⟨s, -, ⟨n, -, -, rfl⟩ | ⟨e, -, -, rfl⟩⟩ := (mem_startFlow _ _ _ _).mp hmem <;> simp [h1, h2]
  have hexit : ∀ f : PipelineError → Bool, (∀ e, f (.ExitHasOutgoing e) = false) →
      (exitFlow utf8 nodes.val edges.val).countP f = 0 := fun f h1 =>
    List.countP_eq_zero.mpr fun error hmem => by
      obtain ⟨x, -, e, -, -, rfl⟩ := (mem_exitFlow _ _ _ _).mp hmem; simp [h1]
  rw [countP_pipelineErrors, countP_pipelineErrors]
  constructor
  · rw [hgraph _ fun _ => rfl, hstart _ (fun _ => rfl) fun _ => rfl, hexit _ fun _ => rfl]
    simp only [startErrors, exitErrors, deref_val]
    rcases startNodes utf8 nodes.val with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      rcases exitNodes utf8 nodes.val with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [isStartRule]
  · rw [hgraph _ fun _ => rfl, hstart _ (fun _ => rfl) fun _ => rfl, hexit _ fun _ => rfl]
    simp only [startErrors, exitErrors, deref_val]
    rcases startNodes utf8 nodes.val with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
      rcases exitNodes utf8 nodes.val with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [isExitRule]

section Invariants

variable (m : StringModel) {utf8 : NodeId → Slice Std.U8} (h : BytesAre utf8) (nodes : alloc.vec.Vec Node)
  (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges)
include m h hfits

-- Quint: models/attractor/pipeline.qnt :: reasonsAreTrue
/-- 挙げた理由はどれも、渡された並びに実際にある。 -/
theorem reasonsAreTrue :
    Pipeline.new nodes edges ⦃ r => ∀ error ∈ reasons r, Holds utf8 nodes.val edges.val error ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨hr, -⟩ error herror
  rw [hr] at herror
  exact (mem_pipelineErrors _ _ _ _).mp herror

-- Quint: models/attractor/pipeline.qnt :: reasonsAreComplete
-- [lean->req~attractor-lint-rule-start-node~1]
-- [lean->req~attractor-lint-rule-terminal-node~1]
-- [lean->req~attractor-lint-rule-reachability~1]
-- [lean->req~attractor-lint-rule-edge-target-exists~1]
-- [lean->req~attractor-lint-rule-start-no-incoming~1]
-- [lean->req~attractor-lint-rule-exit-no-outgoing~1]
/-- 当てはまる理由を全部挙げる。 -/
theorem reasonsAreComplete :
    Pipeline.new nodes edges ⦃ r => ∀ error, Holds utf8 nodes.val edges.val error → error ∈ reasons r ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨hr, -⟩ error herror
  rw [hr]
  exact (mem_pipelineErrors _ _ _ _).mpr herror

-- Quint: models/attractor/pipeline.qnt :: pipelineSatisfiesAllRules
-- [lean->req~attractor-lint-rule-reachability~1]
-- [lean->req~attractor-lint-rule-edge-target-exists~1]
-- [lean->req~attractor-lint-rule-start-no-incoming~1]
-- [lean->req~attractor-lint-rule-exit-no-outgoing~1]
/-- 作れた Pipeline は、Graph の規則と6つの規則をすべて満たす。 -/
theorem pipelineSatisfiesAllRules :
    Pipeline.new nodes edges ⦃ r => ∀ p, r = .Ok p →
      (∀ (i j : Nat) (hi : i < p.graph.nodes.val.length) (hj : j < p.graph.nodes.val.length),
        p.graph.nodes.val[i].id = p.graph.nodes.val[j].id → i = j) ∧
      (∀ e ∈ p.graph.edges.val, IsNode p.graph.nodes.val e.from ∧ IsNode p.graph.nodes.val e.to) ∧
      ∃ s x, startNodes utf8 p.graph.nodes.val = [s] ∧ exitNodes utf8 p.graph.nodes.val = [x] ∧
        (∀ n ∈ p.graph.nodes.val, Reaches p.graph.nodes.val p.graph.edges.val s.id n.id) ∧
        (∀ e ∈ p.graph.edges.val, e.to ≠ s.id ∧ e.from ≠ x.id) ⦄ := by
  apply WP.spec_mono (WP.spec_and (new_spec m h nodes edges hfits) (reasonsAreComplete m h nodes edges hfits))
  rintro r ⟨⟨-, hok⟩, hcomplete⟩ p rfl
  obtain ⟨hgraph, ⟨_, hstart⟩, ⟨_, hexit⟩⟩ := hok
  have none : ∀ error, ¬ Holds utf8 nodes.val edges.val error := fun error herror =>
    List.not_mem_nil (hcomplete error herror)
  simp only [hgraph]
  refine ⟨fun i j hi hj hid => ?_, fun e he => ⟨?_, ?_⟩, _, _, hstart, hexit, fun n hn => ?_, fun e he => ⟨?_, ?_⟩⟩
  · by_contra hne
    exact none (.Graph (.DuplicateNode nodes.val[j].id)) ⟨i, j, hi, hj, hne, hid, rfl⟩
  · by_contra hnode
    exact none (.Graph (.MissingSource e)) ⟨he, fun n hn hid => hnode ⟨n, hn, hid⟩⟩
  · by_contra hnode
    exact none (.Graph (.MissingTarget e)) ⟨he, fun n hn hid => hnode ⟨n, hn, hid⟩⟩
  · by_contra hreach
    exact none (.UnreachableNode n.id) ⟨_, hstart, ⟨n, hn, rfl⟩, hreach⟩
  · exact fun hto => none (.StartHasIncoming e) ⟨_, hstart, he, hto⟩
  · exact fun hfrom => none (.ExitHasOutgoing e) ⟨_, hexit, he, hfrom⟩

-- Quint: models/attractor/pipeline.qnt :: startAndExitAreTheOnlyMatches
-- [lean->req~attractor-lint-rule-start-node~1]
-- [lean->req~attractor-lint-rule-terminal-node~1]
-- [lean->req~attractor-handler-exit-node-by-id~1]
/-- 開始と終端は、形か識別子が合うただ1つの node である。ほかに合う node はない。 -/
theorem startAndExitAreTheOnlyMatches :
    Pipeline.new nodes edges ⦃ r => ∀ p, r = .Ok p →
      ∀ (i : Nat) (hi : i < p.graph.nodes.val.length),
        (IsStart utf8 p.graph.nodes.val[i] ↔ i = p.start.val) ∧
        (IsExit utf8 p.graph.nodes.val[i] ↔ i = p.exit.val) ⦄ := by
  apply WP.spec_mono (WP.spec_and (new_spec m h nodes edges hfits) (pipelineSatisfiesAllRules m h nodes edges hfits))
  rintro r ⟨⟨-, hok⟩, hrules⟩ p rfl i hi
  obtain ⟨hgraph, ⟨hs, hstart⟩, ⟨hx, hexit⟩⟩ := hok
  have distinct := (hrules p rfl).1
  simp only [hgraph] at distinct hi ⊢
  have start_iff : ∀ n ∈ nodes.val, IsStart utf8 n ↔ n = nodes.val[p.start.val] := fun n hn => by
    rw [← List.mem_singleton, ← hstart]
    simp [startNodes, hn]
  have exit_iff : ∀ n ∈ nodes.val, IsExit utf8 n ↔ n = nodes.val[p.exit.val] := fun n hn => by
    rw [← List.mem_singleton, ← hexit]
    simp [exitNodes, hn]
  rw [start_iff _ (List.getElem_mem hi), exit_iff _ (List.getElem_mem hi)]
  exact ⟨⟨fun he => distinct i _ hi hs (by rw [he]), fun he => by subst he; rfl⟩,
    ⟨fun he => distinct i _ hi hx (by rw [he]), fun he => by subst he; rfl⟩⟩

-- Quint: models/attractor/pipeline.qnt :: pipelineKeepsGivenNodesAndEdges
/-- 作れた Pipeline の node と辺は、渡された並びと順序も含めて等しい。node の形と handler も変わらない。 -/
theorem pipelineKeepsGivenNodesAndEdges :
    Pipeline.new nodes edges ⦃ r => ∀ p, r = .Ok p → p.graph.nodes = nodes ∧ p.graph.edges = edges ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨-, hok⟩ p rfl
  obtain ⟨hgraph, -⟩ := hok
  exact ⟨by rw [hgraph], by rw [hgraph]⟩

-- Quint: models/attractor/pipeline.qnt :: triedPipelineIsBuiltOrRejected
/-- `Pipeline::new` は panic せずに必ず終わり、「作れた」か「拒んだ」のどちらかになる。 -/
theorem triedPipelineIsBuiltOrRejected :
    ∃ r, Pipeline.new nodes edges = ok r ∧ ((∃ p, r = .Ok p) ∨ ∃ errors, r = .Err errors) := by
  have hnew := new_spec m h nodes edges hfits
  cases hr : Pipeline.new nodes edges with
  | ret r =>
    refine ⟨r, rfl, ?_⟩
    cases r with
    | Ok p => exact .inl ⟨p, rfl⟩
    | Err errors => exact .inr ⟨errors, rfl⟩
  | _ => simp [hr] at hnew

-- Quint: models/attractor/pipeline.qnt :: rejectionHasReasons
/-- 拒んだことと、理由が1つ以上あることは同値。拒んだときに Pipeline がないことは、`Result` の型が保証する。 -/
theorem rejectionHasReasons :
    Pipeline.new nodes edges ⦃ r => (∃ errors, r = .Err errors) ↔ 0 < (reasons r).length ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨-, hresult⟩
  cases r with
  | Ok p => simp [reasons]
  | Err errors => simpa [reasons, List.length_pos_iff] using hresult

open Classical in
-- Quint: models/attractor/pipeline.qnt :: reasonsAreCounted
/-- node の重なりは id ごとに1件、着けない node は並びの要素ごとに1件、辺の誤りは辺ごとに1件挙げる。開始と終端の数の誤りは
1件にまとめる。開始や終端が1つに決まらなければ、それを起点にする理由は0件。 -/
theorem reasonsAreCounted :
    Pipeline.new nodes edges ⦃ r =>
      (∀ id, (reasons r).count (.Graph (.DuplicateNode id)) = if 2 ≤ occurrencesOf nodes.val id then 1 else 0) ∧
      (∀ e, (reasons r).count (.Graph (.MissingSource e)) =
        if IsNode nodes.val e.from then 0 else edges.val.count e) ∧
      (∀ e, (reasons r).count (.Graph (.MissingTarget e)) =
        if IsNode nodes.val e.to then 0 else edges.val.count e) ∧
      (∀ id, (reasons r).count (.UnreachableNode id) =
        if ∃ s, startNodes utf8 nodes.val = [s] ∧ ¬ Reaches nodes.val edges.val s.id id
        then occurrencesOf nodes.val id else 0) ∧
      (∀ e, (reasons r).count (.StartHasIncoming e) =
        if ∃ s, startNodes utf8 nodes.val = [s] ∧ e.to = s.id then edges.val.count e else 0) ∧
      (∀ e, (reasons r).count (.ExitHasOutgoing e) =
        if ∃ x, exitNodes utf8 nodes.val = [x] ∧ e.from = x.id then edges.val.count e else 0) ∧
      (reasons r).countP isStartRule = (if (startNodes utf8 nodes.val).length = 1 then 0 else 1) ∧
      (reasons r).countP isExitRule = (if (exitNodes utf8 nodes.val).length = 1 then 0 else 1) ⦄ := by
  apply WP.spec_mono (new_spec m h nodes edges hfits)
  rintro r ⟨hr, -⟩
  have swap : ∀ (id : NodeId) (k : Nat), (if occurrencesOf nodes.val id = 0 then k else 0) =
      if IsNode nodes.val id then 0 else k := fun id k => by
    rw [← occurrencesOf_pos]
    by_cases hzero : occurrencesOf nodes.val id = 0 <;> simp [hzero, Nat.pos_iff_ne_zero]
  rw [hr]
  refine ⟨fun id => ?_, fun e => ?_, fun e => ?_, count_unreachable _ _ _, count_incoming _ _ _, count_outgoing _ _ _,
    (countP_ends _ _ _).1, (countP_ends _ _ _).2⟩
  · rw [count_graph, count_duplicate]
  · rw [count_graph, (count_missing _ _ _).1, swap]
  · rw [count_graph, (count_missing _ _ _).2, swap]

end Invariants

/-! ## 前提を満たす例 -/

section Satisfiability

open label.edge_label

/-- `StringModel` の、中身のない宣言を引数に置き換えた形。 -/
def StringModelOps (eq_fn : String → String → Result Bool) (clone_str_fn : String → Result String)
    (clone_label_fn : Option EdgeLabel → Result (Option EdgeLabel)) : Prop :=
  (∀ a b : String, eq_fn a b ⦃ r => r = true ↔ a = b ⦄) ∧
    (∀ s : String, clone_str_fn s = ok s) ∧ ∀ label : Option EdgeLabel, clone_label_fn label = ok label

/-- `BytesAre` の、中身のない宣言を引数に置き換えた形。 -/
def BytesAreOps (deref_fn : String → Result Str) (str_as_bytes_fn : Str → Result (Slice Std.U8))
    (utf8 : NodeId → Slice Std.U8) : Prop :=
  ∀ id : String, ∃ text, deref_fn id = ok text ∧ str_as_bytes_fn text = ok (utf8 id)

/-- 元の宣言を渡すと `StringModel` と同値になる。`StringModel` は構造体なので、等式ではなく同値で示す。 -/
theorem stringModelOps_iff : StringModelOps alloc.string.String.Insts.CoreCmpPartialEqString.eq
    alloc.string.String.Insts.CoreCloneClone.clone
    (core.option.Option.Insts.CoreCloneClone.clone EdgeLabel.Insts.CoreCloneClone) ↔ graph.StringModel :=
  ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- 元の宣言を渡すと `BytesAre` と等しい。 -/
theorem bytesAreOps_eq : BytesAreOps alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
    core.str.Str.as_bytes = BytesAre := rfl

/-- `s` の UTF-8 のバイト列。Aeneas の `toStr` と同じ作り方をする。 -/
def rawUtf8 (s : String) : List Std.U8 := s.toByteArray.toList.map fun x => ⟨x.toBitVec⟩

/-- どの文字列にも値を返すように、`rawUtf8` を `Usize.max` バイトで切ったもの。 -/
def utf8Bytes (s : String) : Slice Std.U8 := Slice.from ((rawUtf8 s).take Usize.max) (List.length_take_le _ _)

/-- `StringModel` と `BytesAre` を同時に満たす関数がある。前提どうしは矛盾しない。 -/
theorem graph_string_model_and_bytes_are_jointly_satisfiable :
    ∃ eq_fn clone_str_fn clone_label_fn deref_fn str_as_bytes_fn utf8,
      StringModelOps eq_fn clone_str_fn clone_label_fn ∧ BytesAreOps deref_fn str_as_bytes_fn utf8 :=
  ⟨fun a b => ok (decide (a = b)), ok, ok, fun s => ok (utf8Bytes s), fun t => ok t, utf8Bytes,
    ⟨fun _ _ => (WP.spec_ok _).mpr decide_eq_true_iff, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨_, rfl, rfl⟩⟩

/-- `Usize.max` バイトに収まる文字列は切られない。 -/
theorem utf8Bytes_val (s : String) (h : (rawUtf8 s).length ≤ Usize.max) : (utf8Bytes s).val = rawUtf8 s := by
  rw [utf8Bytes, Slice.from_val, List.take_of_length_le h]

end Satisfiability

end fraktory_domain.attractor.pipeline
