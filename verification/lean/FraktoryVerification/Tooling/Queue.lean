import FraktoryVerification.Tooling.MergePr
open Aeneas Aeneas.Std Result

namespace fraktory_tool_decision.Queue
open workflow.queue_entry merge_pr.commit_id

abbrev History := Slice (CommitId × CommitId)

/-- 履歴の [lo, hi) は fromId から toId につながる親子の列。 -/
inductive Path (hist : History) (lo : Nat) (fromId : CommitId) : Nat → CommitId → Prop where
  | empty : Path hist lo fromId lo fromId
  | next {i parent commit} : Path hist lo fromId i parent →
      hist.val[i]? = some (commit, parent) → Path hist lo fromId (i + 1) commit

/-- 項目 k の区間は [cut k, cut (k + 1))。隣り合う項目は同じ境界を使う。
最初から最後まで、各項目の両端を結ぶ区間が履歴の各位置をちょうど一度覆う。 -/
def Covers (es : Slice QueueEntry) (hist : History) (first stop cursor : Nat) : Prop :=
  ∃ cut : Nat → Nat, cut first = 0 ∧ cut stop = cursor ∧
    (∀ k, first ≤ k → k < stop →
      ∃ e, es.val[k]? = some e ∧ cut k < cut (k + 1) ∧ cut (k + 1) ≤ cursor ∧
        Path hist (cut k) e.base (cut (k + 1)) e.head) ∧
    (∀ j, j < cursor → ∃! k, first ≤ k ∧ k < stop ∧ cut k ≤ j ∧ j < cut (k + 1))

theorem Covers.append {es : Slice QueueEntry} {hist : History} {first stop cursor newEnd : Nat}
    {e : QueueEntry} (prev : Covers es hist first stop cursor) (hs : first ≤ stop)
    (he : es.val[stop]? = some e) (hlt : cursor < newEnd)
    (path : Path hist cursor e.base newEnd e.head) :
    Covers es hist first (stop + 1) newEnd := by
  obtain ⟨cut, start, finish, valid, once⟩ := prev
  let extended := fun k => if k = stop + 1 then newEnd else cut k
  have keep (k : Nat) (h : k ≤ stop) : extended k = cut k := by
    simp [extended, show k ≠ stop + 1 by omega]
  have endAt : extended (stop + 1) = newEnd := by simp [extended]
  refine ⟨extended, (keep first hs).trans start, endAt, ?_, ?_⟩
  · intro k hk h
    rw [keep k (by omega)]
    by_cases eq : k = stop
    · subst k
      rw [finish, endAt]
      exact ⟨e, he, hlt, le_refl _, path⟩
    · obtain ⟨item, hi, hn, hb, hp⟩ := valid k hk (by omega)
      rw [keep (k + 1) (by omega)]
      exact ⟨item, hi, hn, by omega, hp⟩
  · intro j hj
    by_cases old : j < cursor
    · obtain ⟨k, ⟨hk, hstop, hstart, hend⟩, uniq⟩ := once j old
      refine ⟨k, ?_, ?_⟩
      · dsimp only
        rw [keep k (by omega), keep (k + 1) (by omega)]
        exact ⟨hk, by omega, hstart, hend⟩
      · rintro l ⟨hl, hlstop, hlstart, hlend⟩
        rw [keep l (by omega)] at hlstart
        have lt : l < stop := by
          by_contra! h
          have eq : l = stop := by omega
          rw [eq, finish] at hlstart
          omega
        rw [keep (l + 1) (by omega)] at hlend
        exact uniq l ⟨hl, lt, hlstart, hlend⟩
    · refine ⟨stop, ?_, ?_⟩
      · dsimp only
        rw [keep stop (le_refl _), finish, endAt]
        exact ⟨hs, by omega, by omega, hj⟩
      · rintro k ⟨hk, hstop, _, hend⟩
        by_contra ne
        obtain ⟨_, _, _, hb, _⟩ := valid k hk (by omega)
        rw [keep (k + 1) (by omega)] at hend
        omega

@[step]
theorem unique_spec (e : QueueEntry) (es : Slice QueueEntry) : e.unique es ⦃ _ => True ⦄ := by
  unfold QueueEntry.unique QueueEntry.unique_loop
  apply loop.spec_decr_nat (fun (p : Bool × Std.Usize) => es.length - p.2.val) (fun _ => True)
  · rintro ⟨seen, i⟩ _
    unfold QueueEntry.unique_loop.body
    step*
  · trivial

@[step]
theorem start_spec (es : Slice QueueEntry) (base : CommitId) (i : Std.Usize) :
    merge_group_entries_loop0 es base i ⦃ _ => True ⦄ := by
  unfold merge_group_entries_loop0
  apply loop.spec_decr_nat (fun (j : Std.Usize) => es.length - j.val) (fun _ => True)
  · intro j _
    unfold merge_group_entries_loop0.body
    step*
  · trivial

@[step]
theorem consume_spec (e : QueueEntry) (hist : History) (start : Std.Usize) (base : CommitId) :
    e.consume hist start base ⦃ r => ∀ stop, r = some stop →
      start.val < stop.val ∧ Path hist start.val e.base stop.val e.head ⦄ := by
  unfold QueueEntry.consume
  step as ⟨same, hs⟩
  split
  · rename_i eq
    have hb := hs.mp eq
    subst base
    unfold QueueEntry.consume_loop
    apply loop.spec_decr_nat (fun (p : CommitId × Std.Usize) => hist.length - p.2.val)
      (fun p => start.val ≤ p.2.val ∧ Path hist start.val e.base p.2.val p.1)
    · rintro ⟨parent, i⟩ ⟨hi, path⟩
      dsimp only at hi path
      unfold QueueEntry.consume_loop.body
      dsimp only
      split
      · rename_i hlt
        have bound : i.val < hist.val.length := by scalar_tac
        step as ⟨pair, hp⟩
        obtain ⟨commit, actual⟩ := pair
        step as ⟨okp, hokp⟩
        split
        · rename_i heq
          have link : hist.val[i.val]? = some (commit, parent) := by
            rw [List.getElem?_eq_getElem bound, ← hp, ← hokp.mp heq]
          step
          split
          · simp [WP.spec_ok]
          · step as ⟨j, hj⟩
            step as ⟨done, hd⟩
            split
            · rename_i hdone
              simp only [WP.spec_ok]
              intro stop hstop
              cases hstop
              rw [hj, ← hd.mp hdone]
              exact ⟨by omega, .next path link⟩
            · simp only [WP.spec_ok]
              exact ⟨by scalar_tac, by rw [hj]; exact .next path link, by scalar_tac⟩
        · simp [WP.spec_ok]
      · simp [WP.spec_ok]
    · exact ⟨le_refl _, .empty⟩
  · simp [WP.spec_ok]

/-- 履歴を一覧の順に覆い、末尾は ref の番号とイベントの head を持つ。 -/
def Ordered (es : Slice QueueEntry) (hist : History) (head : CommitId) (last : Std.U64) (lo hi : Nat) : Prop :=
  Covers es hist lo hi hist.length ∧ lo < hi ∧ hi ≤ es.length ∧
    ∃ e, es.val[hi - 1]? = some e ∧ e.number = last ∧ e.head = head

/-- Quint: workflow_ops.qnt の queuePreservesOrderAndRef。 -/
theorem queuePreservesOrderAndRef (es : Slice QueueEntry) (base head : CommitId) (last : Std.U64) (hist : History) :
    merge_group_entries es base head last hist ⦃ r => ∀ lo hi, r = some (lo, hi) →
      Ordered es hist head last lo.val hi.val ⦄ := by
  unfold merge_group_entries
  step as ⟨start⟩
  unfold merge_group_entries_loop1
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.Usize × CommitId) => es.length - p.1.val)
    (fun p => start.val ≤ p.1.val ∧ Covers es hist start.val p.1.val p.2.1.val)
  · rintro ⟨i, cursor, parent⟩ ⟨hs, cover⟩
    dsimp only at hs cover
    unfold merge_group_entries_loop1.body
    dsimp only
    split
    · rename_i hlt
      have bound : i.val < es.val.length := by scalar_tac
      step as ⟨e, he⟩
      have lookup : es.val[i.val]? = some e := by rw [List.getElem?_eq_getElem bound, ← he]
      split
      · simp [WP.spec_ok]
      · step as ⟨distinct⟩
        split
        · step as ⟨result, hr⟩
          cases result with
          | none => simp [WP.spec_ok]
          | some stop =>
            obtain ⟨hlt', path⟩ := hr stop rfl
            have next := cover.append hs lookup hlt' path
            step as ⟨j, hj⟩
            step as ⟨found, hf⟩
            split
            · rename_i hfound
              split
              · simp [WP.spec_ok]
              · rename_i number
                split
                · simp [WP.spec_ok]
                · rename_i full
                  simp only [WP.spec_ok]
                  intro lo hi eq
                  cases eq
                  have hfull : stop.val = hist.length := by scalar_tac
                  have hnum : e.number = last := UScalar.eq_of_val_eq (by simpa using number)
                  rw [hfull] at next
                  unfold Ordered
                  rw [hj]
                  refine ⟨next, by omega, by scalar_tac, e, ?_, hnum, hf.mp hfound⟩
                  simpa using lookup
            · simp only [WP.spec_ok]
              exact ⟨by scalar_tac, by rw [hj]; exact next, by scalar_tac⟩
        · simp [WP.spec_ok]
    · simp [WP.spec_ok]
  · exact ⟨le_refl _, fun _ => 0, rfl, rfl, by simp, by simp⟩

/-- Quint: workflow_ops.qnt の queueCoversHistoryOnce。 -/
theorem queueCoversHistoryOnce (es : Slice QueueEntry) (base head : CommitId) (last : Std.U64) (hist : History) :
    merge_group_entries es base head last hist ⦃ r => ∀ lo hi, r = some (lo, hi) →
      Covers es hist lo.val hi.val hist.length ⦄ := by
  apply WP.spec_mono (queuePreservesOrderAndRef es base head last hist)
  exact fun _ h lo hi eq => (h lo hi eq).1

/-- 履歴 A, B, C に対して一覧を B, A, C とすると、末尾が一致しても順序は保てない。 -/
example (es : Slice QueueEntry) (hist : History) (a b c : QueueEntry)
    (entries : es.val = [b, a, c])
    (history : hist.val = [(a.head, a.base), (b.head, a.head), (c.head, b.head)])
    (different : a.head ≠ b.head) :
    ¬ Ordered es hist c.head c.number 0 3 := by
  rintro ⟨⟨cut, start, finish, valid, _⟩, _⟩
  obtain ⟨e, he, h01, _, path⟩ := valid 0 (by decide) (by decide)
  have h12 := (valid 1 (by decide) (by decide)).choose_spec.2.1
  have h23 := (valid 2 (by decide) (by decide)).choose_spec.2.1
  simp [entries] at he
  subst e
  have size : hist.length = 3 := by simp [Slice.length, history]
  simp only [Nat.reduceAdd] at h01 h12 h23
  have one : cut 1 = 1 := by omega
  rw [start, one] at path
  cases path with
  | next _ link =>
    simp [history] at link
    exact different link.1

end fraktory_tool_decision.Queue
