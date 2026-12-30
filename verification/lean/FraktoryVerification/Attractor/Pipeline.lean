import FraktoryVerification.Attractor.Bytes
import FraktoryVerification.Attractor.Graph
open Aeneas Aeneas.Std Result

/-!
`Pipeline::new` が使う部分の関数が、`models/attractor/pipeline.qnt` の規則の関数と同じ結果を返すことを示す。

| Rust の関数 | 定理 |
| --- | --- |
| `find_start_node`、`find_exit_node` | `find_start_node_spec`、`find_exit_node_spec` |
| `push_edges_into_start`、`push_edges_out_of_exit` | `push_edges_into_start_spec`、`push_edges_out_of_exit_spec` |
| `append` と、`Pipeline::new` の中のループ | `append_spec`、`new_loop_spec` |

前提は2つある。
- `StringModel`（`Graph.lean`）: `String` の `==` と `clone`、`Option` の `clone` の振る舞い。
- `BytesAre`: `NodeId` の `as_str` と `as_bytes` の振る舞い。バイト列 `utf8 id` が id の文字列の UTF-8 であることは、Rust の型と
  試験、MBT が守る。
-/

namespace fraktory_domain.attractor.pipeline

open node edge node_id graph shape graph_error pipeline_error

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

end fraktory_domain.attractor.pipeline
