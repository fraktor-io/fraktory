import FraktoryVerification.Generated.FraktoryDomain
open Aeneas Aeneas.Std Result

/-!
`Graph::new` が、`models/attractor/graph.qnt` の Graph の側の不変条件を、どの長さの node と辺の並びでも満たすことを示す。
定理の名前は不変条件の名前と同じにしている。

| 不変条件 | 定理 |
| --- | --- |
| `nodeIdsAreDistinct` | `nodeIdsAreDistinct` |
| `edgeEndsAreNodes` | `edgeEndsAreNodes` |
| `graphKeepsGivenNodesAndEdges` | `graphKeepsGivenNodesAndEdges` |
| `triedGraphIsBuiltOrRejected` | `triedGraphIsBuiltOrRejected` |
| `rejectionHasReasons` | `rejectionHasReasons` |
| `reasonsAreTrue` | `reasonsAreTrue` |
| `reasonsAreComplete` | `reasonsAreComplete` |
| `missingEndsAreReportedPerEdge` | `missingEndsAreReportedPerEdge` |
| `duplicateNodeIsReportedOnce` | `duplicateNodeIsReportedOnce` |

証明の筋: ループの不変条件から、返る理由の並びがモデルの `graphErrors` と同じ `graphErrors nodes edges` になることを示し
（`new_spec`）、不変条件はその並びの性質として示す。

前提は2つある。
- `StringModel`: `String` の `==` と `clone`、`Option` の `clone` は Aeneas で中身のない宣言になるので、振る舞いを前提にする。
- `Fits`: 理由の並びの長さ（多くても node の数 + 辺の数 × 2）が `usize` に収まる。
-/

namespace fraktory_domain.attractor.graph

open node edge edge_label node_id graph_error

deriving instance DecidableEq for Edge
deriving instance DecidableEq for GraphError

/-- 標準ライブラリの `==` と `clone` の振る舞い。 -/
structure StringModel : Prop where
  eq_spec : ∀ a b : String,
    alloc.string.String.Insts.CoreCmpPartialEqString.eq a b ⦃ r => r = true ↔ a = b ⦄
  clone_eq : ∀ s : String, alloc.string.String.Insts.CoreCloneClone.clone s = ok s
  clone_label_eq : ∀ label : Option EdgeLabel,
    core.option.Option.Insts.CoreCloneClone.clone EdgeLabel.Insts.CoreCloneClone label = ok label

/-- 理由の並びの長さが `usize` に収まる。 -/
def Fits (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) : Prop :=
  nodes.length + 2 * edges.length ≤ Usize.max

/-! ## モデルの関数 -/

/-- モデルの `occurrences`。 -/
def occurrencesOf (nodes : List Node) (id : NodeId) : Nat := nodes.countP fun n => decide (n.id = id)

/-- モデルの `duplicateErrors`。`seen` は、すでに見た node。 -/
def duplicateErrors (seen : List Node) : List Node → List GraphError
  | [] => []
  | n :: rest =>
    (if occurrencesOf seen n.id = 1 then [.DuplicateNode n.id] else []) ++ duplicateErrors (seen ++ [n]) rest

/-- モデルの `sourceErrors` と `targetErrors` を、この順につなげたもの。 -/
def endErrors (nodes : List Node) (e : Edge) : List GraphError :=
  (if occurrencesOf nodes e.from = 0 then [.MissingSource e] else []) ++
    (if occurrencesOf nodes e.to = 0 then [.MissingTarget e] else [])

/-- モデルの `graphErrors`。 -/
def graphErrors (nodes : List Node) (edges : List Edge) : List GraphError :=
  duplicateErrors [] nodes ++ edges.flatMap (endErrors nodes)

/-! ## Rust の関数がモデルの関数と一致すること -/

private theorem clone_id (m : StringModel) (id : NodeId) : NodeId.Insts.CoreCloneClone.clone id = ok id := by
  unfold NodeId.Insts.CoreCloneClone.clone
  simp [m.clone_eq]

private theorem clone_edge (m : StringModel) (e : Edge) : Edge.Insts.CoreCloneClone.clone e = ok e := by
  unfold Edge.Insts.CoreCloneClone.clone
  simp [clone_id m, m.clone_label_eq]

/-- `occurrences` は panic せず、その id の node の数を返す。 -/
theorem occurrences_spec (m : StringModel) (nodes : Slice Node) (id : NodeId) :
    occurrences nodes id ⦃ r => r.val = occurrencesOf nodes.val id ⦄ := by
  unfold occurrences SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter occurrences_loop
  simp only [bind_ok]
  apply loop.spec_decr_nat (fun (x : core.slice.iter.Iter Node × Std.Usize) => nodes.length - x.1.i)
    (fun x => x.1.slice = nodes ∧ x.1.i ≤ nodes.length ∧
      x.2.val + occurrencesOf (nodes.val.drop x.1.i) id = occurrencesOf nodes.val id)
  · rintro ⟨⟨slice, i⟩, count⟩ ⟨hslice, hi, hcount⟩
    dsimp only at hslice hi hcount
    subst hslice
    unfold occurrences_loop.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < slice.val.length := by scalar_tac
      have hdrop : slice.val.drop i = slice.val[i] :: slice.val.drop (i + 1) := List.drop_eq_getElem_cons hlt'
      rw [hdrop] at hcount
      simp only [bind_ok, Node.impl.id, NodeId.Insts.CoreCmpPartialEqNodeId.eq]
      apply WP.spec_bind (m.eq_spec _ _)
      intro b hb
      have hle : occurrencesOf slice.val id ≤ slice.val.length := List.countP_le_length
      have hlen : slice.val.length ≤ Usize.max := slice.property
      split
      · rename_i hbt
        have hid : slice.val[i].id = id := hb.mp hbt
        simp only [occurrencesOf, List.countP_cons, hid, decide_true, ite_true] at hcount hle
        step as ⟨ count1, hcount1 ⟩
        and_intros <;> first | scalar_tac | (simp only [occurrencesOf]; scalar_tac)
      · rename_i hbf
        have hid : ¬ slice.val[i].id = id := fun h => hbf (hb.mpr h)
        simp only [occurrencesOf, List.countP_cons, hid, decide_false] at hcount
        simp only [WP.spec_ok]
        refine ⟨⟨trivial, by scalar_tac, ?_⟩, by scalar_tac⟩
        simpa [occurrencesOf] using hcount
    · rename_i hge
      have : slice.val.drop i = [] := List.drop_eq_nil_of_le (by scalar_tac)
      simp only [bind_ok]
      simpa [this, occurrencesOf] using hcount
  · exact ⟨rfl, Nat.zero_le _, by simp⟩

private theorem new_loop0_spec (m : StringModel) (nodes : alloc.vec.Vec Node) :
    Graph.new_loop0 ⟨⟨alloc.vec.Vec.deref nodes, 0⟩, 0#usize⟩ nodes (alloc.vec.Vec.new GraphError) ⦃ r =>
      r.val = duplicateErrors [] nodes.val ∧ r.length ≤ nodes.length ⦄ := by
  unfold Graph.new_loop0
  have hslice : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  apply loop.spec_decr_nat
    (fun (x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Node) × alloc.vec.Vec GraphError) =>
      nodes.length - x.1.iter.i)
    (fun x => x.1.iter.slice = alloc.vec.Vec.deref nodes ∧ x.1.iter.i ≤ nodes.length ∧ x.1.count.val = x.1.iter.i ∧
      x.2.length ≤ x.1.iter.i ∧
      x.2.val ++ duplicateErrors (nodes.val.take x.1.iter.i) (nodes.val.drop x.1.iter.i) = duplicateErrors [] nodes.val)
  · rintro ⟨⟨⟨slice, i⟩, count⟩, errors⟩ ⟨hs, hi, hc, hlen, herr⟩
    dsimp only at hs hi hc hlen herr
    subst hs
    have hmax : nodes.val.length ≤ Usize.max := nodes.property
    unfold Graph.new_loop0.body core.iter.adapters.enumerate.IteratorEnumerate.next
    dsimp only [core.iter.traits.iterator.IteratorSliceIter]
    unfold core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < nodes.val.length := by simpa [hslice] using hlt
      have hdrop : nodes.val.drop i = nodes.val[i] :: nodes.val.drop (i + 1) := List.drop_eq_getElem_cons hlt'
      have htake : nodes.val.take i ++ [nodes.val[i]] = nodes.val.take (i + 1) := List.take_append_getElem hlt'
      rw [hdrop, duplicateErrors, htake] at herr
      simp only [bind_ok]
      step as ⟨ count1, hcount1 ⟩
      step as ⟨ s, hs, hslen ⟩
      have hs' : s.val = nodes.val.take i := by simp [hs, List.slice, hc]
      simp only [Node.impl.id, bind_ok]
      apply WP.spec_bind (occurrences_spec m s _)
      intro k hk
      rw [hs'] at hk
      have hget : (alloc.vec.Vec.deref nodes)[i] = nodes.val[i] := List.getElem_of_eq hslice _
      rw [hget] at hk ⊢
      split
      · rename_i hk1
        have h1 : occurrencesOf (nodes.val.take i) nodes.val[i].id = 1 := by rw [← hk, hk1]; rfl
        rw [ite_eq_left h1] at herr
        simp only [clone_id m, bind_ok]
        step as ⟨ errors1, herrors1 ⟩
        and_intros <;> first | trivial | scalar_tac | (rw [herrors1]; simpa using herr)
      · rename_i hk1
        have h1 : ¬ occurrencesOf (nodes.val.take i) nodes.val[i].id = 1 := by scalar_tac
        rw [ite_eq_right h1] at herr
        simp only [WP.spec_ok]
        and_intros <;> first | trivial | scalar_tac
    · rename_i hge
      have hge' : nodes.val.length ≤ i := by simpa [hslice] using hge
      simp only [bind_ok]
      rw [List.drop_eq_nil_of_le hge', duplicateErrors, List.append_nil] at herr
      simpa [herr] using (by scalar_tac : errors.length ≤ nodes.length)
  · refine ⟨rfl, Nat.zero_le _, rfl, ?_, ?_⟩ <;> simp

private theorem new_loop1_spec (m : StringModel) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge)
    (errors0 : alloc.vec.Vec GraphError) (h0 : errors0.length ≤ nodes.length) (hfits : Fits nodes edges) :
    Graph.new_loop1 ⟨alloc.vec.Vec.deref edges, 0⟩ nodes errors0 ⦃ r =>
      r.val = errors0.val ++ edges.val.flatMap (endErrors nodes.val) ⦄ := by
  unfold Graph.new_loop1
  have hslice : (alloc.vec.Vec.deref edges).val = edges.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  have hnodes : (alloc.vec.Vec.deref nodes).val = nodes.val := by simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]
  unfold Fits at hfits
  apply loop.spec_decr_nat
    (fun (x : core.slice.iter.Iter Edge × alloc.vec.Vec GraphError) => edges.length - x.1.i)
    (fun x => x.1.slice = alloc.vec.Vec.deref edges ∧ x.1.i ≤ edges.length ∧
      x.2.length ≤ nodes.length + 2 * x.1.i ∧
      x.2.val ++ (edges.val.drop x.1.i).flatMap (endErrors nodes.val) =
        errors0.val ++ edges.val.flatMap (endErrors nodes.val))
  · rintro ⟨⟨slice, i⟩, errors⟩ ⟨hs, hi, hlen, herr⟩
    dsimp only at hs hi hlen herr
    subst hs
    unfold Graph.new_loop1.body core.slice.iter.IteratorSliceIter.next
    dsimp only
    split
    · rename_i hlt
      have hlt' : i < edges.val.length := by simpa [hslice] using hlt
      have hdrop : edges.val.drop i = edges.val[i] :: edges.val.drop (i + 1) := List.drop_eq_getElem_cons hlt'
      rw [hdrop, List.flatMap_cons, endErrors] at herr
      have hget : (alloc.vec.Vec.deref edges)[i] = edges.val[i] := List.getElem_of_eq hslice _
      simp only [bind_ok, Edge.impl.from, Edge.impl.to, hget, clone_edge m]
      apply WP.spec_bind (occurrences_spec m _ _)
      intro k hk
      rw [hnodes] at hk
      have zero_iff : ∀ {k : Std.Usize} {n : Nat}, k.val = n → (k = 0#usize ↔ n = 0) := by
        intro k n h
        constructor <;> intro <;> scalar_tac
      apply WP.spec_bind (Pₘ := fun errors1 : alloc.vec.Vec GraphError =>
        errors1.val = errors.val ++
          (if occurrencesOf nodes.val edges.val[i].from = 0 then [.MissingSource edges.val[i]] else []) ∧
        errors1.length ≤ nodes.length + 2 * i + 1)
      · by_cases h : k = 0#usize
        · rw [ite_eq_left h, ite_eq_left ((zero_iff hk).mp h)]
          step as ⟨ errors1, herrors1 ⟩
          exact ⟨herrors1, by scalar_tac⟩
        · rw [ite_eq_right h, ite_eq_right (fun hn => h ((zero_iff hk).mpr hn))]
          simp only [WP.spec_ok, List.append_nil, true_and]
          scalar_tac
      · rintro errors1 ⟨herrors1, hlen1⟩
        apply WP.spec_bind (occurrences_spec m _ _)
        intro k1 hk1
        rw [hnodes] at hk1
        split
        · rename_i h
          rw [ite_eq_left ((zero_iff hk1).mp h)] at herr
          step as ⟨ errors2, herrors2 ⟩
          and_intros <;> first | trivial | scalar_tac | (rw [herrors2, herrors1, ← herr]; simp)
        · rename_i h
          rw [ite_eq_right (fun hn => h ((zero_iff hk1).mpr hn))] at herr
          simp only [WP.spec_ok]
          and_intros <;> first | trivial | scalar_tac | (rw [herrors1, ← herr]; simp)
    · rename_i hge
      have hge' : edges.val.length ≤ i := by simpa [hslice] using hge
      simp only [bind_ok]
      rw [List.drop_eq_nil_of_le hge'] at herr
      exact (WP.spec_ok _).mpr (by simpa using herr)
  · exact ⟨rfl, Nat.zero_le _, by simpa using h0, by simp⟩

/-- 返る理由の並び。作れたときは空。 -/
def reasons : core.result.Result Graph (alloc.vec.Vec GraphError) → List GraphError
  | .Ok _ => []
  | .Err errors => errors.val

/-- `Graph::new` は panic しない。返る理由はモデルの `graphErrors` と、順序も含めて一致する。理由がなければ渡された並びのままの
Graph を、あれば `Err` を返す。 -/
theorem new_spec (m : StringModel) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges) :
    Graph.new nodes edges ⦃ r =>
      reasons r = graphErrors nodes.val edges.val ∧
      match r with
      | .Ok g => g = { nodes, edges }
      | .Err errors => errors.val ≠ [] ⦄ := by
  unfold Graph.new core.slice.Slice.iter core.iter.traits.iterator.Iterator.enumerate.trait_default
    core.iter.traits.iterator.Iterator.enumerate.default
  simp only [bind_ok]
  apply WP.spec_bind (new_loop0_spec m nodes)
  rintro errors ⟨herrors, hlen⟩
  apply WP.spec_bind (new_loop1_spec m nodes edges errors hlen hfits)
  intro errors1 herrors1
  rw [herrors] at herrors1
  unfold alloc.vec.Vec.is_empty
  simp only [bind_ok]
  split
  · rename_i h
    have hnil : errors1.val = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    simp only [WP.spec_ok, reasons, and_true]
    rw [graphErrors, ← herrors1, hnil]
  · rename_i h
    simp only [WP.spec_ok, reasons]
    refine ⟨herrors1, fun hnil => h ?_⟩
    simp [hnil]

/-! ## 不変条件 -/

/-- 理由が、渡された並びに実際にある。 -/
def Holds (nodes : List Node) (edges : List Edge) : GraphError → Prop
  | .DuplicateNode id => ∃ (i j : Nat) (hi : i < nodes.length) (hj : j < nodes.length),
      i ≠ j ∧ nodes[i].id = id ∧ nodes[j].id = id
  | .MissingSource e => e ∈ edges ∧ ∀ n ∈ nodes, n.id ≠ e.from
  | .MissingTarget e => e ∈ edges ∧ ∀ n ∈ nodes, n.id ≠ e.to

private theorem occurrencesOf_cons (n : Node) (l : List Node) (id : NodeId) :
    occurrencesOf (n :: l) id = occurrencesOf l id + if n.id = id then 1 else 0 := by
  by_cases h : n.id = id <;> simp [occurrencesOf, h]

private theorem occurrencesOf_append (l l' : List Node) (id : NodeId) :
    occurrencesOf (l ++ l') id = occurrencesOf l id + occurrencesOf l' id := by
  simp [occurrencesOf, List.countP_append]

private theorem occurrencesOf_eq_zero (l : List Node) (id : NodeId) :
    occurrencesOf l id = 0 ↔ ∀ n ∈ l, n.id ≠ id := by
  simp [occurrencesOf, List.countP_eq_zero]

/-- 同じ id の node が2つ以上あることと、違う位置に同じ id の node があることは同値。 -/
private theorem two_le_occurrencesOf (l : List Node) (edges : List Edge) (id : NodeId) :
    2 ≤ occurrencesOf l id ↔ Holds l edges (.DuplicateNode id) := by
  have hcount : occurrencesOf l id = (l.map (·.id)).count id := by
    simp only [occurrencesOf, List.count, List.countP_map]
    rfl
  rw [hcount, ← List.duplicate_iff_two_le_count, List.duplicate_iff_exists_distinct_get]
  constructor
  · rintro ⟨i, j, hij, h1, h2⟩
    exact ⟨i, j, by simpa using i.isLt, by simpa using j.isLt, fun h => Nat.ne_of_lt hij h, by simpa using h1.symm,
      by simpa using h2.symm⟩
  · rintro ⟨i, j, hi, hj, hne, h1, h2⟩
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact ⟨⟨i, by simpa using hi⟩, ⟨j, by simpa using hj⟩, h, by simp [h1], by simp [h2]⟩
    · exact ⟨⟨j, by simpa using hj⟩, ⟨i, by simpa using hi⟩, h, by simp [h2], by simp [h1]⟩

/-- `duplicateErrors` が id を挙げる回数。まだ2つ目を見ておらず、全体で2つ以上あるときに1回、ほかでは0回。 -/
private theorem count_duplicateErrors (id : NodeId) (l : List Node) : ∀ seen : List Node,
    (duplicateErrors seen l).count (.DuplicateNode id) =
      if occurrencesOf seen id ≤ 1 ∧ 2 ≤ occurrencesOf seen id + occurrencesOf l id then 1 else 0 := by
  induction l with
  | nil =>
    intro seen
    have h0 : occurrencesOf [] id = 0 := rfl
    rw [ite_eq_right (by rw [h0]; scalar_tac)]
    rfl
  | cons n l ih =>
    intro seen
    have h1 : occurrencesOf (seen ++ [n]) id = occurrencesOf seen id + if n.id = id then 1 else 0 := by
      rw [occurrencesOf_append, occurrencesOf_cons]
      simp [occurrencesOf]
    rw [duplicateErrors, List.count_append, ih, h1, occurrencesOf_cons]
    by_cases hid : n.id = id
    · subst hid
      by_cases hs : occurrencesOf seen n.id = 1
      · simp [hs]
      · simp only [hs, ite_true, ite_false, List.count_nil, Nat.zero_add]
        congr 1
        apply propext
        constructor <;> intro h <;> constructor <;> scalar_tac
    · have hhead : (if occurrencesOf seen n.id = 1 then [GraphError.DuplicateNode n.id] else []).count
          (.DuplicateNode id) = 0 := by
        split <;> simp [hid]
      rw [hhead]
      simp [hid]

private theorem count_duplicates_missing (error : GraphError) (h : ∀ id, .DuplicateNode id ≠ error) (l : List Node) :
    ∀ seen, (duplicateErrors seen l).count error = 0 := by
  induction l with
  | nil => intro seen; rfl
  | cons n l ih =>
    intro seen
    rw [duplicateErrors, List.count_append, ih]
    split <;> simp [h]

/-- 辺の側の理由の件数。端の node がない辺は、並びにある本数だけ挙がる。 -/
private theorem count_ends (nodes : List Node) (edges : List Edge) (id : NodeId) (e : Edge) :
    (edges.flatMap (endErrors nodes)).count (.DuplicateNode id) = 0 ∧
    (edges.flatMap (endErrors nodes)).count (.MissingSource e) =
      (if occurrencesOf nodes e.from = 0 then edges.count e else 0) ∧
    (edges.flatMap (endErrors nodes)).count (.MissingTarget e) =
      (if occurrencesOf nodes e.to = 0 then edges.count e else 0) := by
  induction edges with
  | nil => simp
  | cons e' edges ih =>
    rw [List.flatMap_cons, List.count_append, List.count_append, List.count_append, ih.1, ih.2.1, ih.2.2]
    by_cases he : e' = e
    · subst he
      by_cases h : occurrencesOf nodes e'.from = 0 <;> by_cases h' : occurrencesOf nodes e'.to = 0 <;>
        simp [endErrors, h, h', Nat.add_comm]
    · by_cases h : occurrencesOf nodes e'.from = 0 <;> by_cases h' : occurrencesOf nodes e'.to = 0 <;>
        simp [endErrors, h, h', he]

private theorem count_duplicate (nodes : List Node) (edges : List Edge) (id : NodeId) :
    (graphErrors nodes edges).count (.DuplicateNode id) = if 2 ≤ occurrencesOf nodes id then 1 else 0 := by
  rw [graphErrors, List.count_append, count_duplicateErrors, (count_ends _ _ _ ⟨id, id, none⟩).1]
  have h0 : occurrencesOf [] id = 0 := rfl
  simp [h0]

private theorem count_missing (nodes : List Node) (edges : List Edge) (e : Edge) :
    (graphErrors nodes edges).count (.MissingSource e) =
      (if occurrencesOf nodes e.from = 0 then edges.count e else 0) ∧
    (graphErrors nodes edges).count (.MissingTarget e) =
      (if occurrencesOf nodes e.to = 0 then edges.count e else 0) := by
  rw [graphErrors, List.count_append, List.count_append, (count_ends _ _ e.from e).2.1, (count_ends _ _ e.to e).2.2]
  simp [count_duplicates_missing]

/-- 挙げる理由は、並びに実際にある理由とちょうど一致する。 -/
private theorem mem_graphErrors (nodes : List Node) (edges : List Edge) (error : GraphError) :
    error ∈ graphErrors nodes edges ↔ Holds nodes edges error := by
  rw [← List.count_pos_iff]
  cases error with
  | DuplicateNode id =>
    rw [count_duplicate, ← two_le_occurrencesOf]
    split <;> simp [*]
  | MissingSource e =>
    rw [(count_missing _ _ _).1, Holds, ← occurrencesOf_eq_zero]
    split <;> simp [*]
  | MissingTarget e =>
    rw [(count_missing _ _ _).2, Holds, ← occurrencesOf_eq_zero]
    split <;> simp [*]

section Invariants

variable (m : StringModel) (nodes : alloc.vec.Vec Node) (edges : alloc.vec.Vec Edge) (hfits : Fits nodes edges)
include m hfits

-- Quint: models/attractor/graph.qnt :: reasonsAreTrue
/-- 挙げた理由はどれも、渡された並びに実際にある。 -/
theorem reasonsAreTrue :
    Graph.new nodes edges ⦃ r => ∀ error ∈ reasons r, Holds nodes.val edges.val error ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨hr, -⟩ error herror
  rw [hr] at herror
  exact (mem_graphErrors _ _ _).mp herror

-- Quint: models/attractor/graph.qnt :: reasonsAreComplete
/-- 当てはまる理由を全部挙げる。 -/
theorem reasonsAreComplete :
    Graph.new nodes edges ⦃ r => ∀ error, Holds nodes.val edges.val error → error ∈ reasons r ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨hr, -⟩ error herror
  rw [hr]
  exact (mem_graphErrors _ _ _).mpr herror

-- Quint: models/attractor/graph.qnt :: nodeIdsAreDistinct
/-- 作れた Graph の中で、node の id は重ならない。 -/
theorem nodeIdsAreDistinct :
    Graph.new nodes edges ⦃ r => ∀ g, r = .Ok g →
      ∀ (i j : Nat) (hi : i < g.nodes.val.length) (hj : j < g.nodes.val.length),
        g.nodes.val[i].id = g.nodes.val[j].id → i = j ⦄ := by
  apply WP.spec_mono (WP.spec_and (new_spec m nodes edges hfits) (reasonsAreComplete m nodes edges hfits))
  rintro r ⟨⟨-, hok⟩, hcomplete⟩ g rfl i j hi hj hid
  dsimp only at hok
  subst hok
  by_contra hne
  exact List.not_mem_nil (hcomplete (.DuplicateNode nodes.val[j].id) ⟨i, j, hi, hj, hne, hid, rfl⟩)

-- Quint: models/attractor/graph.qnt :: edgeEndsAreNodes
/-- 作れた Graph の辺の両端は、その Graph にある node を指す。 -/
theorem edgeEndsAreNodes :
    Graph.new nodes edges ⦃ r => ∀ g, r = .Ok g →
      ∀ e ∈ g.edges.val, (∃ n ∈ g.nodes.val, n.id = e.from) ∧ (∃ n ∈ g.nodes.val, n.id = e.to) ⦄ := by
  apply WP.spec_mono (WP.spec_and (new_spec m nodes edges hfits) (reasonsAreComplete m nodes edges hfits))
  rintro r ⟨⟨-, hok⟩, hcomplete⟩ g rfl e he
  dsimp only at hok
  subst hok
  constructor <;> by_contra hnone <;> push Not at hnone
  · exact List.not_mem_nil (hcomplete (.MissingSource e) ⟨he, hnone⟩)
  · exact List.not_mem_nil (hcomplete (.MissingTarget e) ⟨he, hnone⟩)

-- Quint: models/attractor/graph.qnt :: graphKeepsGivenNodesAndEdges
/-- 作れた Graph の node と辺は、渡された並びと順序も含めて等しい。node の形と handler も変わらない。 -/
theorem graphKeepsGivenNodesAndEdges :
    Graph.new nodes edges ⦃ r => ∀ g, r = .Ok g → g.nodes = nodes ∧ g.edges = edges ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨-, hok⟩ g rfl
  dsimp only at hok
  subst hok
  exact ⟨rfl, rfl⟩

-- Quint: models/attractor/graph.qnt :: triedGraphIsBuiltOrRejected
/-- `Graph::new` は panic せずに必ず終わり、「作れた」か「拒んだ」のどちらかになる。 -/
theorem triedGraphIsBuiltOrRejected :
    ∃ r, Graph.new nodes edges = ok r ∧ ((∃ g, r = .Ok g) ∨ ∃ errors, r = .Err errors) := by
  have h := new_spec m nodes edges hfits
  cases hr : Graph.new nodes edges with
  | ret r =>
    refine ⟨r, rfl, ?_⟩
    cases r with
    | Ok g => exact .inl ⟨g, rfl⟩
    | Err errors => exact .inr ⟨errors, rfl⟩
  | _ => simp [hr] at h

-- Quint: models/attractor/graph.qnt :: rejectionHasReasons
/-- 拒んだことと、理由が1つ以上あることは同値。拒んだときに Graph がないことは、`Result` の型が保証する。 -/
theorem rejectionHasReasons :
    Graph.new nodes edges ⦃ r => (∃ errors, r = .Err errors) ↔ 0 < (reasons r).length ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨-, h⟩
  cases r with
  | Ok g => simp [reasons]
  | Err errors => simpa [reasons, List.length_pos_iff] using h

-- Quint: models/attractor/graph.qnt :: missingEndsAreReportedPerEdge
/-- 端の node がない辺は、並びにある本数と同じ件数だけ挙げる。端の node があれば0件。 -/
theorem missingEndsAreReportedPerEdge :
    Graph.new nodes edges ⦃ r => ∀ e ∈ edges.val,
      ((∃ n ∈ nodes.val, n.id = e.from) → (reasons r).count (.MissingSource e) = 0) ∧
      ((∀ n ∈ nodes.val, n.id ≠ e.from) → (reasons r).count (.MissingSource e) = edges.val.count e) ∧
      ((∃ n ∈ nodes.val, n.id = e.to) → (reasons r).count (.MissingTarget e) = 0) ∧
      ((∀ n ∈ nodes.val, n.id ≠ e.to) → (reasons r).count (.MissingTarget e) = edges.val.count e) ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨hr, -⟩ e -
  rw [hr, (count_missing _ _ _).1, (count_missing _ _ _).2]
  have present : ∀ id, (∃ n ∈ nodes.val, n.id = id) → ¬ occurrencesOf nodes.val id = 0 := by
    rintro id ⟨n, hn, hid⟩ h
    exact (occurrencesOf_eq_zero _ _).mp h n hn hid
  exact ⟨fun h => ite_eq_right (present _ h), fun h => ite_eq_left ((occurrencesOf_eq_zero _ _).mpr h),
    fun h => ite_eq_right (present _ h), fun h => ite_eq_left ((occurrencesOf_eq_zero _ _).mpr h)⟩

-- Quint: models/attractor/graph.qnt :: duplicateNodeIsReportedOnce
/-- 同じ id の重なりは、node がいくつあっても1回だけ挙げる。 -/
theorem duplicateNodeIsReportedOnce :
    Graph.new nodes edges ⦃ r => ∀ id, (reasons r).count (.DuplicateNode id) ≤ 1 ⦄ := by
  apply WP.spec_mono (new_spec m nodes edges hfits)
  rintro r ⟨hr, -⟩ id
  rw [hr, count_duplicate]
  split <;> simp

end Invariants

end fraktory_domain.attractor.graph
