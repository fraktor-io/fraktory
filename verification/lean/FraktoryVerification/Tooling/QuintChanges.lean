import FraktoryVerification.Generated.FraktoryToolDecision
import FraktoryVerification.Tooling.Workflow

/-!
# `crates/fraktory-tool-decision/src/workflow/quint_changes` の証明

`models/tooling/quint_changes.qnt` の不変条件に対応する性質を、任意の数のモデル、変更、`import` について示す。

| Quint の不変条件 | 定理 |
| --- | --- |
| `otherEventsRunAll` | `otherEventsRunAll` |
| `noBaseRunsAll` | `noBaseRunsAll` |
| `unknownChangesRunAll` | `unknownChangesRunAll` |
| `infrastructureRunsAll` | `infrastructureRunsAll` |
| `unknownModelRunsAll` | `unknownModelRunsAll` |
| `unknownImportsRunAll` | `unknownImportsRunAll` |
| `narrowsOtherwise` | `narrowsOtherwise` |
| `changedModelsSelected` | `changedModelsSelected` |
| `importersSelected` | `importersSelected` |
| `selectsOnlyDependents` | `selectsOnlyDependents` |
| `noModelChangeSelectsNone` | `noModelChangeSelectsNone` |

## Quint のモデルとの違い

Quint は有限の範囲で判断の全体を調べ、ここでは同じ性質を一般の入力で証明する。

| 対象 | Quint | ここ |
| --- | --- | --- |
| モデルの数 | `COUNT = 4` | 任意の `count : Std.Usize` |
| base | `"sha"`、`"empty"`、`"zeros"` の3つの名前 | 任意のバイト列。空か `0` だけかは `MutateModel.EmptyOrZeros` で表す |
| 変更 | 分類を済ませた `Changes`（印とモデルの番号の集合） | 任意の長さの `ChangedPath` の列 |
| `import` | 番号の範囲を絞った集合 | 任意の長さの `ModelImport` の列 |
| 選ばれるモデル | 直接の `import` ごとに確かめる `importersSelected` と `selectsOnlyDependents` | `Relation.ReflTransGen` で届くこととの同値（`mark_dependents_spec`、`selectsExactlyDependents`） |

Quint は分類の済んだ変更から始めるので、パスの分類 `PathKind.of` を扱わない。ここで、どのパスでも panic しないこと
（`path_kind_no_panic`）と、`.qnt` で終わるパスを「関係がない」に分類しないこと（`qntIsNeverUnrelated`）を補う。
`is_infrastructure` が並べる具体的なパスの一覧はここでは証明せず、Rust の単体試験と PBT
（`crates/fraktory-tool-decision/tests/quint_changes.rs`）で確かめる。コミットかどうかと、git や `.qnt` からの読み取りは
入力として受け取る。

`import` をたどる関係 `DependsOn` は、`Relation.ReflTransGen`（反射推移閉包）で定める。前提のある定理には、前提を満たす入力を
`_satisfiable` の定理で示す。
-/

namespace fraktory_tool_decision.QuintChanges

open Aeneas Aeneas.Std WP Result
open workflow.quint_changes
open quint_base_source changed_path full_run_reason model_import path_kind verify_scope

/-! ### 仕様 -/

/-- どの `import` も、一覧の中のモデルを指し、読み込まれる側が前にある。 -/
def InOrder (imports : List ModelImport) (count : Nat) : Prop :=
  ∀ m ∈ imports, m.imported.val < m.importer.val ∧ m.importer.val < count

/-- `a` が `b` を直接 `import` する。 -/
def Imports (imports : List ModelImport) (a b : Nat) : Prop :=
  ∃ m ∈ imports, m.importer.val = a ∧ m.imported.val = b

/-- `a` が `b` と同じか、`b` を直接または間接に `import` する。 -/
def DependsOn (imports : List ModelImport) : Nat → Nat → Prop := Relation.ReflTransGen (Imports imports)

/-- `i` 番目のモデルが変わった。 -/
def Changed (changed : List ChangedPath) (i : Nat) : Prop := ∃ m, ChangedPath.Model m ∈ changed ∧ m.val = i

/-- モデルの範囲では収まらない変更がある。 -/
def Beyond (changed : List ChangedPath) (count : Nat) : Prop :=
  .Infrastructure ∈ changed ∨ .UnknownModel ∈ changed ∨ ∃ m, ChangedPath.Model m ∈ changed ∧ count ≤ m.val

/-- 比べられる base がある。 -/
def Comparable (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool) : Prop :=
  source ≠ .None ∧ isCommit = true ∧ ¬MutateModel.EmptyOrZeros base

/-- 変更と `import` がどちらも読めて、モデルの範囲に収まる。 -/
def Known (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Nat) : Prop :=
  (∃ cs, changed = some cs ∧ ¬Beyond cs.val count) ∧ ∃ ms, imports = some ms ∧ InOrder ms.val count

/-- `i` 番目が選ばれている。 -/
def On (selected : Slice Bool) (i : Nat) : Prop := selected.val[i]? = some true

/-! ### 走査 -/

@[local step]
private theorem is_ordered_spec (m : ModelImport) (count : Std.Usize) :
    m.is_ordered count ⦃ b => b = true ↔ m.imported.val < m.importer.val ∧ m.importer.val < count.val ⦄ := by
  unfold ModelImport.is_ordered
  split <;> simp [*, WP.spec_ok] <;> scalar_tac

private theorem forall_take_succ {α : Type} {l : List α} {n : Nat} {P : α → Prop} (h : n < l.length) :
    (∀ x ∈ l.take (n + 1), P x) ↔ (∀ x ∈ l.take n, P x) ∧ P l[n] := by
  rw [List.take_succ_eq_append_getElem h]
  simp only [List.mem_append, List.mem_singleton]
  constructor
  · exact fun all => ⟨fun x hx => all x (Or.inl hx), all _ (Or.inr rfl)⟩
  · rintro ⟨all, last⟩ x (hx | rfl)
    · exact all x hx
    · exact last

@[local step]
private theorem all_ordered_spec (imports : Slice ModelImport) (count : Std.Usize) :
    decide.all_ordered_loop imports count 0#usize ⦃ b => b = true ↔ InOrder imports.val count.val ⦄ := by
  unfold decide.all_ordered_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => imports.length - i.val)
    (fun i => i.val ≤ imports.length ∧
      ∀ m ∈ imports.val.take i.val, m.imported.val < m.importer.val ∧ m.importer.val < count.val)
  · rintro index ⟨hi, seen⟩
    unfold decide.all_ordered_loop.body
    dsimp only
    split
    · have hlt : index.val < imports.val.length := by scalar_tac
      step as ⟨m, hm⟩
      have mem : m ∈ imports.val := hm ▸ List.getElem_mem hlt
      step as ⟨b, hb⟩
      split
      · rename_i ordered
        step as ⟨next, hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hnext, forall_take_succ hlt]
        exact ⟨seen, hm ▸ hb.mp ordered⟩
      · rename_i disordered
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        exact fun all => disordered (hb.mpr (all m mem))
    · have all : imports.val.take index.val = imports.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok, true_iff]
      exact seen
  · exact ⟨Nat.zero_le _, by simp⟩

/-- 変更1件が、モデルの範囲に収まる。 -/
def Within (count : Nat) : ChangedPath → Prop
  | .Infrastructure => False
  | .UnknownModel => False
  | .Model m => m.val < count
  | .Unrelated => True

private theorem not_beyond_iff (changed : List ChangedPath) (count : Nat) :
    ¬Beyond changed count ↔ ∀ c ∈ changed, Within count c := by
  constructor
  · rintro h (_ | m | _ | _) hc
    · exact h (Or.inl hc)
    · exact Nat.lt_of_not_le fun le => h (Or.inr (Or.inr ⟨m, hc, le⟩))
    · exact h (Or.inr (Or.inl hc))
    · trivial
  · rintro all (h | h | ⟨m, h, le⟩)
    · exact all _ h
    · exact all _ h
    · exact Nat.not_lt.mpr le (all _ h)

@[local step]
private theorem change_beyond_models_spec (changed : Slice ChangedPath) (count : Std.Usize) :
    decide.change_beyond_models_loop changed count 0#usize ⦃ r => r = none ↔ ¬Beyond changed.val count.val ⦄ := by
  unfold decide.change_beyond_models_loop
  simp only [not_beyond_iff]
  apply loop.spec_decr_nat (fun (i : Std.Usize) => changed.length - i.val)
    (fun i => i.val ≤ changed.length ∧ ∀ c ∈ changed.val.take i.val, Within count.val c)
  · rintro index ⟨hi, seen⟩
    unfold decide.change_beyond_models_loop.body
    dsimp only
    split
    · have hlt : index.val < changed.val.length := by scalar_tac
      step as ⟨c, hc⟩
      have mem : c ∈ changed.val := hc ▸ List.getElem_mem hlt
      have go (inside : Within count.val c) :
          ∀ x ∈ changed.val.take (index.val + 1), Within count.val x := by
        rw [forall_take_succ hlt]
        exact ⟨seen, hc ▸ inside⟩
      have stop (outside : ¬Within count.val c) : ¬∀ x ∈ changed.val, Within count.val x :=
        fun all => outside (all c mem)
      split
      · simpa [WP.spec_ok] using stop (by simp [Within])
      · split
        · simpa [WP.spec_ok] using stop (by simp only [Within]; scalar_tac)
        · step as ⟨next, hnext⟩
          exact ⟨by scalar_tac, by rw [hnext]; exact go (by simp only [Within]; scalar_tac), by scalar_tac⟩
      · simpa [WP.spec_ok] using stop (by simp [Within])
      · step as ⟨next, hnext⟩
        exact ⟨by scalar_tac, by rw [hnext]; exact go (by simp [Within]), by scalar_tac⟩
    · have all : changed.val.take index.val = changed.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok, true_iff]
      exact seen
  · exact ⟨Nat.zero_le _, by simp⟩

/-! ### 範囲を絞れるか -/

/-- `decide` は panic せず、絞るのは、比べられる base があり、変更と `import` がすべて分かるときだけ。 -/
theorem decide_spec (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize) :
    decide.decide source base isCommit changed imports count ⦃ s =>
      s = .Dependents ↔ Comparable source base isCommit ∧ Known changed imports count.val ⦄ := by
  unfold decide.decide decide.change_beyond_models decide.all_ordered Comparable Known
  cases source <;> cases isCommit <;> cases changed <;> cases imports <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;> step* <;> simp [*] <;> agrind

/-- 絞らないときは、理由をつけてすべての検査を求める。 -/
private theorem full_of_not_dependents {s : VerifyScope} (h : s ≠ .Dependents) : ∃ reason, s = .Full reason := by
  cases s with
  | Full reason => exact ⟨reason, rfl⟩
  | Dependents => exact absurd rfl h

/-- 絞れる条件が1つでも欠ければ、すべての検査を求める。 -/
private theorem runs_all (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (h : ¬(Comparable source base isCommit ∧ Known changed imports count.val)) :
    decide.decide source base isCommit changed imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  WP.spec_mono (decide_spec source base isCommit changed imports count)
    fun _ e => full_of_not_dependents fun d => h (e.mp d)

/-- `pull_request` と `merge_group` のほか（`push`、`schedule`、`workflow_dispatch`、未知のイベント）は base を持たない。 -/
theorem of_spec (event : Slice Std.U8) :
    QuintBaseSource.of event ⦃ s =>
      s = .None ↔ ¬Workflow.PullRequestEvent event ∧ ¬Workflow.MergeGroup event ⦄ := by
  unfold QuintBaseSource.of
  step as ⟨pr, hpr⟩
  step as ⟨isPr, hisPr⟩
  have hp : isPr = true ↔ Workflow.PullRequestEvent event := by
    rw [hisPr, hpr]; rfl
  split
  · rename_i yes
    simp [hp.mp yes, WP.spec_ok]
  · step as ⟨mg, hmg⟩
    step as ⟨isMg, hisMg⟩
    have hm : isMg = true ↔ Workflow.MergeGroup event := by
      rw [hisMg, hmg]; rfl
    split <;> rename_i no yes <;> simp [*, ← hp, ← hm, WP.spec_ok]

/-- `pull_request` と `merge_group` のほかのイベントでは、ほかの入力が何であっても、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: otherEventsRunAll -/
theorem otherEventsRunAll (event base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (other : ¬Workflow.PullRequestEvent event ∧ ¬Workflow.MergeGroup event) :
    (do
      let source ← QuintBaseSource.of event
      decide.decide source base isCommit changed imports count) ⦃ s => ∃ reason, s = .Full reason ⦄ := by
  apply WP.spec_bind (of_spec event)
  rintro source hs
  exact runs_all _ _ _ _ _ _ fun h => h.1.1 (hs.mpr other)

/-- base が空、`0` だけ、またはコミットでなければ、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: noBaseRunsAll -/
theorem noBaseRunsAll (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (h : MutateModel.EmptyOrZeros base ∨ isCommit = false) :
    decide.decide source base isCommit changed imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  runs_all _ _ _ _ _ _ fun k => by
    rcases h with h | h
    · exact k.1.2.2 h
    · simp [h] at k; exact absurd k.1.2.1 (by simp)

/-- 変更の一覧が読めなければ、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: unknownChangesRunAll -/
theorem unknownChangesRunAll (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (imports : Option (Slice ModelImport)) (count : Std.Usize) :
    decide.decide source base isCommit none imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  runs_all _ _ _ _ _ _ fun k => by simp [Known] at k

/-- 検査そのものが依存するファイルが変わったら、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: infrastructureRunsAll -/
theorem infrastructureRunsAll (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Slice ChangedPath) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (h : ChangedPath.Infrastructure ∈ changed.val) :
    decide.decide source base isCommit (some changed) imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  runs_all _ _ _ _ _ _ fun k => by
    obtain ⟨_, ⟨_, e, inside⟩, _⟩ := k
    cases e
    exact inside (Or.inl h)

/-- 検査が届かない `.qnt` か、一覧の外の番号のモデルが変わったら、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: unknownModelRunsAll -/
theorem unknownModelRunsAll (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Slice ChangedPath) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (h : ChangedPath.UnknownModel ∈ changed.val ∨ ∃ m, ChangedPath.Model m ∈ changed.val ∧ count.val ≤ m.val) :
    decide.decide source base isCommit (some changed) imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  runs_all _ _ _ _ _ _ fun k => by
    obtain ⟨_, ⟨_, e, inside⟩, _⟩ := k
    cases e
    exact inside (Or.inr h)

/-- `import` が読めないか、順に並ばない（循環を含む）なら、すべての検査を求める。
Quint: models/tooling/quint_changes.qnt :: unknownImportsRunAll -/
theorem unknownImportsRunAll (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (h : ∀ ms, imports = some ms → ¬InOrder ms.val count.val) :
    decide.decide source base isCommit changed imports count ⦃ s => ∃ reason, s = .Full reason ⦄ :=
  runs_all _ _ _ _ _ _ fun k => by
    obtain ⟨_, _, ms, e, order⟩ := k
    exact h ms e order

/-- すべて分かっていれば絞る。いつもすべてを求める判断に退化していない。
Quint: models/tooling/quint_changes.qnt :: narrowsOtherwise -/
theorem narrowsOtherwise (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Option (Slice ChangedPath)) (imports : Option (Slice ModelImport)) (count : Std.Usize)
    (comparable : Comparable source base isCommit) (known : Known changed imports count.val) :
    decide.decide source base isCommit changed imports count ⦃ s => s = .Dependents ⦄ :=
  WP.spec_mono (decide_spec source base isCommit changed imports count) fun _ e => e.mpr ⟨comparable, known⟩

/-- 循環する `import` は順に並ばない。だから `unknownImportsRunAll` がすべての検査を求める。 -/
theorem cycle_is_not_in_order (imports : List ModelImport) (count a b : Nat)
    (forward : Imports imports a b) (back : DependsOn imports b a) : ¬InOrder imports count := by
  intro order
  have down : ∀ x y, DependsOn imports x y → y ≤ x := by
    intro x y h
    induction h with
    | refl => exact Nat.le_refl _
    | tail _ step ih =>
      obtain ⟨m, hm, rfl, rfl⟩ := step
      exact Nat.le_trans (Nat.le_of_lt (order m hm).1) ih
  obtain ⟨m, hm, rfl, rfl⟩ := forward
  exact Nat.not_lt.mpr (down _ _ back) (order m hm).1

/-! ### 変わったモデルに依存するモデル -/

private theorem on_lt {selected : Slice Bool} {i : Nat} (h : On selected i) : i < selected.val.length := by
  unfold On at h
  exact (List.getElem?_eq_some_iff.mp h).1

/-- 1か所を選ぶ。 -/
private theorem update_true_spec (selected : Slice Bool) (i : Std.Usize) (h : i.val < selected.length) :
    Slice.update selected i true ⦃ r => r.val.length = selected.val.length ∧
      ∀ j, On r j ↔ On selected j ∨ j = i.val ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  refine ⟨by simp, fun j => ?_⟩
  by_cases e : i.val = j
  · subst e
    simp [On, h]
  · simp [On, e, Ne.symm e, eq_comm]

@[local step]
private theorem mark_changed_spec (changed : Slice ChangedPath) (selected : Slice Bool) :
    dependents.mark_changed_loop changed selected 0#usize ⦃ r => r.val.length = selected.val.length ∧
      ∀ i, On r i ↔ On selected i ∨ i < selected.val.length ∧ Changed changed.val i ⦄ := by
  unfold dependents.mark_changed_loop
  apply loop.spec_decr_nat (fun (p : Slice Bool × Std.Usize) => changed.length - p.2.val)
    (fun p => p.2.val ≤ changed.length ∧ p.1.val.length = selected.val.length ∧
      ∀ i, On p.1 i ↔ On selected i ∨ i < selected.val.length ∧ Changed (changed.val.take p.2.val) i)
  · rintro ⟨current, index⟩ ⟨hi, len, seen⟩
    dsimp only at hi len seen
    unfold dependents.mark_changed_loop.body
    dsimp only
    split
    · have hlt : index.val < changed.val.length := by scalar_tac
      step as ⟨c, hc⟩
      have grow (i : Nat) : Changed (changed.val.take (index.val + 1)) i ↔
          Changed (changed.val.take index.val) i ∨ ∃ m, c = .Model m ∧ m.val = i := by
        unfold Changed
        rw [List.take_succ_eq_append_getElem hlt, ← hc]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨m, old | new, e⟩
          · exact Or.inl ⟨m, old, e⟩
          · exact Or.inr ⟨m, new.symm, e⟩
        · rintro (⟨m, old, e⟩ | ⟨m, new, e⟩)
          · exact ⟨m, Or.inl old, e⟩
          · exact ⟨m, Or.inr new.symm, e⟩
      have body : (match c with
          | .Infrastructure => ok current
          | .Model model => if model < Slice.len current then Slice.update current model true else ok current
          | .UnknownModel => ok current
          | .Unrelated => ok current) ⦃ r => r.val.length = selected.val.length ∧
            ∀ i, On r i ↔ On selected i ∨
              i < selected.val.length ∧ Changed (changed.val.take (index.val + 1)) i ⦄ := by
        cases c with
        | Model m =>
          dsimp only
          split
          · rename_i inside
            apply WP.spec_mono (update_true_spec current m (by scalar_tac))
            rintro r ⟨rlen, ron⟩
            refine ⟨rlen.trans len, fun i => ?_⟩
            rw [ron, seen, grow]
            have : m.val < selected.val.length := by scalar_tac
            constructor
            · rintro ((h | h) | rfl)
              · exact Or.inl h
              · exact Or.inr ⟨h.1, Or.inl h.2⟩
              · exact Or.inr ⟨this, Or.inr ⟨m, rfl, rfl⟩⟩
            · rintro (h | ⟨lt, h | ⟨_, e, rfl⟩⟩)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr ⟨lt, h⟩)
              · cases e; exact Or.inr rfl
          · rename_i outside
            simp only [WP.spec_ok]
            refine ⟨len, fun i => ?_⟩
            rw [seen, grow]
            have : ¬m.val < selected.val.length := by scalar_tac
            constructor
            · rintro (h | h)
              · exact Or.inl h
              · exact Or.inr ⟨h.1, Or.inl h.2⟩
            · rintro (h | ⟨lt, h | ⟨_, e, rfl⟩⟩)
              · exact Or.inl h
              · exact Or.inr ⟨lt, h⟩
              · cases e; exact absurd lt this
        | _ => simpa [WP.spec_ok, grow] using ⟨len, seen⟩
      apply WP.spec_bind body
      rintro r ⟨rlen, ron⟩
      step as ⟨next, hnext⟩
      exact ⟨by scalar_tac, rlen, by rw [hnext]; exact ron, by scalar_tac⟩
    · have all : changed.val.take index.val = changed.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok]
      exact ⟨len, seen⟩
  · exact ⟨Nat.zero_le _, rfl, by simp [Changed]⟩

@[local step]
private theorem imports_selected_spec (model : Std.Usize) (imports : Slice ModelImport) (selected : Slice Bool) :
    dependents.imports_selected_loop model imports selected 0#usize ⦃ b =>
      b = true ↔ ∃ j, Imports imports.val model.val j ∧ On selected j ⦄ := by
  unfold dependents.imports_selected_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => imports.length - i.val)
    (fun i => i.val ≤ imports.length ∧
      ∀ m ∈ imports.val.take i.val, ¬(m.importer.val = model.val ∧ On selected m.imported.val))
  · rintro index ⟨hi, seen⟩
    unfold dependents.imports_selected_loop.body
    dsimp only
    split
    · have hlt : index.val < imports.val.length := by scalar_tac
      step as ⟨m, hm⟩
      have mem : m ∈ imports.val := hm ▸ List.getElem_mem hlt
      have go (miss : ¬(m.importer.val = model.val ∧ On selected m.imported.val)) :
          ∀ x ∈ imports.val.take (index.val + 1), ¬(x.importer.val = model.val ∧ On selected x.imported.val) := by
        rw [forall_take_succ hlt]
        exact ⟨seen, hm ▸ miss⟩
      split
      · rename_i same
        split
        · rename_i inside
          step as ⟨b, hb⟩
          have hon : b = true ↔ On selected m.imported.val := by
            unfold On
            rw [List.getElem?_eq_getElem (by scalar_tac), hb]
            simp
          split
          · rename_i yes
            simp only [WP.spec_ok, true_iff]
            exact ⟨_, ⟨m, mem, by rw [same], rfl⟩, hon.mp yes⟩
          · rename_i no
            step as ⟨next, hnext⟩
            exact ⟨by scalar_tac, by rw [hnext]; exact go fun h => no (hon.mpr h.2), by scalar_tac⟩
        · rename_i outside
          step as ⟨next, hnext⟩
          exact ⟨by scalar_tac, by rw [hnext]; exact go fun h => outside (by have := on_lt h.2; scalar_tac),
            by scalar_tac⟩
      · rename_i differs
        step as ⟨next, hnext⟩
        exact ⟨by scalar_tac, by rw [hnext]; exact go fun h => differs (UScalar.eq_of_val_eq h.1), by scalar_tac⟩
    · have all : imports.val.take index.val = imports.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨j, ⟨m, hm, ha, rfl⟩, on⟩
      exact seen m hm ⟨ha, on⟩
  · exact ⟨Nat.zero_le _, by simp⟩

private theorem depends_on_iff (imports : List ModelImport) (a b : Nat) :
    DependsOn imports a b ↔ a = b ∨ ∃ c, Imports imports a c ∧ DependsOn imports c b :=
  Relation.ReflTransGen.cases_head_iff

/-- `mark_dependents` の前半を終えた選択 `start` から、`import` をたどって届く選択になる。 -/
private theorem mark_dependents_loop_spec (imports : Slice ModelImport) (start : Slice Bool)
    (order : InOrder imports.val start.val.length) :
    dependents.mark_dependents_loop imports start 0#usize ⦃ r => r.val.length = start.val.length ∧
      ∀ i, i < start.val.length → (On r i ↔ ∃ j, On start j ∧ DependsOn imports.val i j) ⦄ := by
  unfold dependents.mark_dependents_loop
  apply loop.spec_decr_nat (fun (p : Slice Bool × Std.Usize) => start.length - p.2.val)
    (fun p => p.2.val ≤ start.length ∧ p.1.val.length = start.val.length ∧
      (∀ i, i < p.2.val → (On p.1 i ↔ ∃ j, On start j ∧ DependsOn imports.val i j)) ∧
      ∀ i, p.2.val ≤ i → (On p.1 i ↔ On start i))
  · rintro ⟨current, index⟩ ⟨hi, len, done, rest⟩
    dsimp only at hi len done rest
    unfold dependents.mark_dependents_loop.body dependents.imports_selected
    dsimp only
    split
    · have hlt : index.val < start.val.length := by scalar_tac
      step as ⟨b, hb⟩
      -- `index` が選ばれるのは、もともと選ばれているか、選ばれた前のモデルを `import` するとき。
      have here : On current index.val ∨ b = true ↔ ∃ j, On start j ∧ DependsOn imports.val index.val j := by
        rw [rest _ (Nat.le_refl _), hb]
        constructor
        · rintro (h | ⟨c, step, on⟩)
          · exact ⟨_, h, .refl⟩
          · have before : c < index.val := by
              obtain ⟨m, hm, ha, rfl⟩ := step
              exact ha ▸ (order m hm).1
            obtain ⟨j, hj, path⟩ := (done c before).mp on
            exact ⟨j, hj, .head step path⟩
        · rintro ⟨j, hj, path⟩
          rcases (depends_on_iff _ _ _).mp path with rfl | ⟨c, step, tail⟩
          · exact Or.inl hj
          · have before : c < index.val := by
              obtain ⟨m, hm, ha, rfl⟩ := step
              exact ha ▸ (order m hm).1
            exact Or.inr ⟨c, step, (done c before).mpr ⟨j, hj, tail⟩⟩
      have body : (if b then Slice.update current index true else ok current) ⦃ r =>
          r.val.length = start.val.length ∧ ∀ i, On r i ↔ On current i ∨ (b = true ∧ i = index.val) ⦄ := by
        split
        · rename_i yes
          apply WP.spec_mono (update_true_spec current index (by scalar_tac))
          rintro r ⟨rlen, ron⟩
          exact ⟨rlen.trans len, fun i => by rw [ron]; simp [yes]⟩
        · rename_i no
          simp only [WP.spec_ok]
          exact ⟨len, fun i => by simp [no]⟩
      apply WP.spec_bind body
      rintro r ⟨rlen, ron⟩
      step as ⟨next, hnext⟩
      refine ⟨by scalar_tac, rlen, fun i h => ?_, fun i h => ?_, by scalar_tac⟩
      · rw [ron]
        by_cases e : i = index.val
        · subst e
          simpa using here
        · rw [← done i (by scalar_tac)]
          simp [e]
      · rw [ron, rest i (by scalar_tac)]
        have : i ≠ index.val := by scalar_tac
        simp [this]
    · simp only [WP.spec_ok]
      exact ⟨len, fun i h => done i (by scalar_tac)⟩
  · exact ⟨Nat.zero_le _, rfl, by simp, by simp⟩

/-- 選ばれるのは、もともと選ばれていたか変わったモデルと、それに直接または間接に依存するモデルで、ほかにない。 -/
theorem mark_dependents_spec (changed : Slice ChangedPath) (imports : Slice ModelImport) (selected : Slice Bool)
    (order : InOrder imports.val selected.val.length) :
    dependents.mark_dependents changed imports selected ⦃ r => r.val.length = selected.val.length ∧
      ∀ i, i < selected.val.length →
        (On r i ↔ ∃ j, (On selected j ∨ Changed changed.val j) ∧ DependsOn imports.val i j) ⦄ := by
  unfold dependents.mark_dependents dependents.mark_changed
  step as ⟨start, len, marked⟩
  apply WP.spec_mono (mark_dependents_loop_spec imports start (len ▸ order))
  rintro r ⟨rlen, ron⟩
  refine ⟨rlen.trans len, fun i hi => ?_⟩
  rw [ron i (len ▸ hi)]
  constructor
  · rintro ⟨j, hj, path⟩
    rcases (marked j).mp hj with h | h
    · exact ⟨j, Or.inl h, path⟩
    · exact ⟨j, Or.inr h.2, path⟩
  · rintro ⟨j, h | h, path⟩
    · exact ⟨j, (marked j).mpr (Or.inl h), path⟩
    · have le : j ≤ i := by
        clear h ron
        induction path with
        | refl => exact Nat.le_refl _
        | tail _ step ih =>
          obtain ⟨m, hm, rfl, rfl⟩ := step
          exact Nat.le_trans (Nat.le_of_lt (order m hm).1) ih
      exact ⟨j, (marked j).mpr (Or.inr ⟨Nat.lt_of_le_of_lt le hi, h⟩), path⟩

/-- 何も選ばれていない。CI はここから始める。 -/
def Unselected (selected : Slice Bool) : Prop := ∀ i, ¬On selected i

/-- `decide` が絞ると決めたら、選ばれるのは、変わったモデルに直接または間接に依存するモデルとちょうど一致する。 -/
theorem selectsExactlyDependents (source : QuintBaseSource) (base : Slice Std.U8) (isCommit : Bool)
    (changed : Slice ChangedPath) (imports : Slice ModelImport) (count : Std.Usize) (selected : Slice Bool)
    (length : selected.val.length = count.val) (unselected : Unselected selected) :
    decide.decide source base isCommit (some changed) (some imports) count ⦃ s => s = .Dependents →
      dependents.mark_dependents changed imports selected ⦃ r => r.val.length = count.val ∧ ∀ i, i < count.val →
        (On r i ↔ ∃ j, Changed changed.val j ∧ DependsOn imports.val i j) ⦄ ⦄ := by
  apply WP.spec_mono (decide_spec source base isCommit (some changed) (some imports) count)
  intro s e narrowed
  obtain ⟨_, _, ms, hms, order⟩ := e.mp narrowed
  cases hms
  apply WP.spec_mono (mark_dependents_spec changed imports selected (length ▸ order))
  rintro r ⟨rlen, ron⟩
  refine ⟨rlen.trans length, fun i hi => ?_⟩
  rw [ron i (length ▸ hi)]
  simp only [unselected _, false_or]

/-- 反射性：変わったモデルは選ばれる。
Quint: models/tooling/quint_changes.qnt :: changedModelsSelected -/
theorem changedModelsSelected (changed : Slice ChangedPath) (imports : Slice ModelImport) (selected : Slice Bool)
    (order : InOrder imports.val selected.val.length) :
    dependents.mark_dependents changed imports selected ⦃ r =>
      ∀ i, i < selected.val.length → Changed changed.val i → On r i ⦄ :=
  WP.spec_mono (mark_dependents_spec changed imports selected order)
    fun _ h i hi c => (h.2 i hi).mpr ⟨i, Or.inr c, .refl⟩

/-- 推移性：選ばれたモデルに直接または間接に依存するモデルは選ばれる。
Quint: models/tooling/quint_changes.qnt :: importersSelected -/
theorem importersSelected (changed : Slice ChangedPath) (imports : Slice ModelImport) (selected : Slice Bool)
    (order : InOrder imports.val selected.val.length) :
    dependents.mark_dependents changed imports selected ⦃ r =>
      ∀ i j, i < selected.val.length → DependsOn imports.val i j → On r j → On r i ⦄ := by
  apply WP.spec_mono (mark_dependents_spec changed imports selected order)
  rintro r ⟨len, ron⟩ i j hi path on
  obtain ⟨k, hk, tail⟩ := (ron j (len ▸ on_lt on)).mp on
  exact (ron i hi).mpr ⟨k, hk, path.trans tail⟩

/-- 選ばれたモデルは、変わったモデルに直接または間接に依存する。無関係なモデルは選ばれない。
Quint: models/tooling/quint_changes.qnt :: selectsOnlyDependents -/
theorem selectsOnlyDependents (changed : Slice ChangedPath) (imports : Slice ModelImport) (selected : Slice Bool)
    (order : InOrder imports.val selected.val.length) (unselected : Unselected selected) :
    dependents.mark_dependents changed imports selected ⦃ r =>
      ∀ i, On r i → ∃ j, Changed changed.val j ∧ DependsOn imports.val i j ⦄ := by
  apply WP.spec_mono (mark_dependents_spec changed imports selected order)
  rintro r ⟨len, ron⟩ i on
  obtain ⟨j, h | h, path⟩ := (ron i (len ▸ on_lt on)).mp on
  · exact absurd h (unselected j)
  · exact ⟨j, h, path⟩

/-- モデルが1つも変わっていなければ、1つも選ばれない。
Quint: models/tooling/quint_changes.qnt :: noModelChangeSelectsNone -/
theorem noModelChangeSelectsNone (changed : Slice ChangedPath) (imports : Slice ModelImport) (selected : Slice Bool)
    (order : InOrder imports.val selected.val.length) (unselected : Unselected selected)
    (none : ∀ i, ¬Changed changed.val i) :
    dependents.mark_dependents changed imports selected ⦃ r => Unselected r ⦄ :=
  WP.spec_mono (selectsOnlyDependents changed imports selected order unselected)
    fun _ h i on => by
      obtain ⟨j, c, _⟩ := h i on
      exact none j c

/-- 単調性：変更か、もとの選択を増やしても、選ばれたモデルは減らない。 -/
theorem mark_dependents_monotone (changed more : Slice ChangedPath) (imports : Slice ModelImport)
    (selected wider : Slice Bool) (order : InOrder imports.val selected.val.length)
    (length : wider.val.length = selected.val.length) (grows : ∀ i, Changed changed.val i → Changed more.val i)
    (widens : ∀ i, On selected i → On wider i) :
    dependents.mark_dependents changed imports selected ⦃ r =>
      dependents.mark_dependents more imports wider ⦃ r' => ∀ i, On r i → On r' i ⦄ ⦄ := by
  apply WP.spec_mono (mark_dependents_spec changed imports selected order)
  rintro r ⟨len, ron⟩
  apply WP.spec_mono (mark_dependents_spec more imports wider (length ▸ order))
  rintro r' ⟨_, ron'⟩ i on
  have hi := len ▸ on_lt on
  obtain ⟨j, h, path⟩ := (ron i hi).mp on
  exact (ron' i (length ▸ hi)).mpr ⟨j, h.imp (widens j) (grows j), path⟩

/-- 冪等性：結果からもう一度たどっても、選択は変わらない。 -/
theorem mark_dependents_idempotent (changed : Slice ChangedPath) (imports : Slice ModelImport)
    (selected : Slice Bool) (order : InOrder imports.val selected.val.length) :
    dependents.mark_dependents changed imports selected ⦃ r =>
      dependents.mark_dependents changed imports r ⦃ r' => ∀ i, On r' i ↔ On r i ⦄ ⦄ := by
  apply WP.spec_mono (mark_dependents_spec changed imports selected order)
  rintro r ⟨len, ron⟩
  apply WP.spec_mono (mark_dependents_spec changed imports r (len ▸ order))
  rintro r' ⟨len', ron'⟩ i
  constructor
  · intro on
    have hi := len' ▸ on_lt on
    obtain ⟨j, h | h, path⟩ := (ron' i hi).mp on
    · obtain ⟨k, hk, tail⟩ := (ron j (len ▸ on_lt h)).mp h
      exact (ron i (len ▸ hi)).mpr ⟨k, hk, path.trans tail⟩
    · exact (ron i (len ▸ hi)).mpr ⟨j, Or.inr h, path⟩
  · exact fun on => (ron' i (on_lt on)).mpr ⟨i, Or.inl on, .refl⟩

/-! ### 変更したパスの分類 -/

/-- `path` が `suffix` で終わる。 -/
def EndsWith (path suffix : List Std.U8) : Prop :=
  suffix.length ≤ path.length ∧ Gate.HoldsAt path (path.length - suffix.length) suffix

@[local step]
private theorem ends_with_spec (path suffix : Slice Std.U8) :
    path_kind.ends_with path suffix ⦃ b => b = true ↔ EndsWith path.val suffix.val ⦄ := by
  unfold path_kind.ends_with EndsWith
  dsimp only
  split
  · step as ⟨start, hstart⟩
    apply WP.spec_mono (Gate.holds_at_exact_spec path start suffix)
    intro b hb
    have e : start.val = path.val.length - suffix.val.length := by scalar_tac
    rw [hb, e]
    exact ⟨fun h => ⟨by scalar_tac, h⟩, fun h => h.2⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    have := h.1
    scalar_tac

@[local step]
private theorem is_infrastructure_spec (path : Slice Std.U8) : path_kind.is_infrastructure path ⦃ _ => True ⦄ := by
  unfold path_kind.is_infrastructure
  step*

/-- パスの分類は、どのパスでも panic しない。 -/
theorem path_kind_no_panic (path : Slice Std.U8) : PathKind.of path ⦃ _ => True ⦄ := by
  unfold PathKind.of
  step*

/-- `.qnt` の 4 バイト（ASCII）。 -/
def QntBytes : List Std.U8 := [46#u8, 113#u8, 110#u8, 116#u8]

/-- `.qnt` で終わるパスは、どこにあっても「関係がない」には分類されない。 -/
theorem qntIsNeverUnrelated (path : Slice Std.U8) (qnt : EndsWith path.val QntBytes) :
    PathKind.of path ⦃ kind => kind = .Infrastructure ∨ kind = .Model ⦄ := by
  unfold PathKind.of
  step as ⟨infrastructure⟩
  split
  · simp [WP.spec_ok]
  · step as ⟨suffix, hsuffix⟩
    step as ⟨b, hb⟩
    have yes : b = true := hb.mpr (by rw [hsuffix]; exact qnt)
    simp [yes, WP.spec_ok]

/-! ### 前提を満たす例 -/

/-- 4件までの一覧。 -/
private def short {α : Type} (l : List α) (h : l.length ≤ 4) : Slice α := Slice.from l (by scalar_tac)

/-- 1番が0番を、2番が1番を `import` する。`types`、`value_rules`、`graph` の並びと同じ形。 -/
private def chain : Slice ModelImport := short [⟨1#usize, 0#usize⟩, ⟨2#usize, 1#usize⟩] (by simp)

/-- 0番と1番が互いに `import` する。 -/
private def cycle : Slice ModelImport := short [⟨1#usize, 0#usize⟩, ⟨0#usize, 1#usize⟩] (by simp)

private def firstChanged : Slice ChangedPath := short [.Unrelated, .Model 0#usize] (by simp)

private def nothing : Slice Bool := short [false, false, false, false] (by simp)

private def commit : Slice Std.U8 := short [97#u8] (by simp)

private theorem chain_in_order : InOrder chain.val nothing.val.length := by
  simp [InOrder, chain, nothing, short]

private theorem nothing_unselected : Unselected nothing := by
  intro i on
  match i with
  | 0 | 1 | 2 | 3 => simp [On, nothing, short] at on
  | n + 4 => simp [On, nothing, short] at on

private theorem commit_comparable : Comparable .PullRequest commit true := by
  refine ⟨by simp, rfl, fun h => ?_⟩
  have := h 0 (by simp [commit, short])
  simp [commit, short] at this

private theorem first_changed : Changed firstChanged.val 0 :=
  ⟨0#usize, by simp [firstChanged, short], rfl⟩

private theorem chain_depends : DependsOn chain.val 2 0 :=
  .head ⟨⟨2#usize, 1#usize⟩, by simp [chain, short], rfl, rfl⟩
    (.single ⟨⟨1#usize, 0#usize⟩, by simp [chain, short], rfl, rfl⟩)

/-- 絞れる入力がある。`decide_spec` の右辺と `narrowsOtherwise` の前提を満たす。 -/
theorem narrowsOtherwise_satisfiable :
    ∃ source base isCommit changed imports, ∃ count : Std.Usize,
      Comparable source base isCommit ∧ Known changed imports count.val ∧
        decide.decide source base isCommit changed imports count ⦃ s => s = .Dependents ⦄ := by
  have known : Known (some firstChanged) (some chain) (4#usize).val :=
    ⟨⟨_, rfl, by simp [Beyond, firstChanged, short]⟩, _, rfl, by simp [InOrder, chain, short]⟩
  exact ⟨_, _, _, _, _, _, commit_comparable, known, narrowsOtherwise _ _ _ _ _ _ commit_comparable known⟩

/-- `push` は base を持たないイベントで、すべての検査を求める。 -/
theorem otherEventsRunAll_satisfiable :
    ∃ event : Slice Std.U8, ¬Workflow.PullRequestEvent event ∧ ¬Workflow.MergeGroup event :=
  ⟨short [112#u8, 117#u8, 115#u8, 104#u8] (by simp), by
    simp [Workflow.PullRequestEvent, Workflow.PullRequestBytes, Workflow.MergeGroup, Workflow.MergeGroupBytes, short]⟩

/-- 空の base、`0` だけの base、コミットでない base がある。 -/
theorem noBaseRunsAll_satisfiable :
    MutateModel.EmptyOrZeros (short [] (by simp)) ∧ MutateModel.EmptyOrZeros (short [48#u8, 48#u8] (by simp)) ∧
      ∃ isCommit, isCommit = false := by
  refine ⟨fun i h => ?_, fun i h => ?_, false, rfl⟩
  · simp [short] at h
  · match i with
    | 0 | 1 => simp [short]
    | n + 2 => simp [short] at h

theorem infrastructureRunsAll_satisfiable :
    ∃ changed : Slice ChangedPath, ChangedPath.Infrastructure ∈ changed.val :=
  ⟨short [.Infrastructure] (by simp), by simp [short]⟩

theorem unknownModelRunsAll_satisfiable :
    (∃ changed : Slice ChangedPath, ChangedPath.UnknownModel ∈ changed.val) ∧
      ∃ changed : Slice ChangedPath, ∃ m, ChangedPath.Model m ∈ changed.val ∧ (4#usize).val ≤ m.val :=
  ⟨⟨short [.UnknownModel] (by simp), by simp [short]⟩,
    short [.Model 4#usize] (by simp), 4#usize, by simp [short]⟩

/-- 互いに `import` する2つのモデルは、どの数え方でも順に並ばない。`cycle_is_not_in_order` の前提も満たす。 -/
theorem unknownImportsRunAll_satisfiable :
    Imports cycle.val 1 0 ∧ DependsOn cycle.val 0 1 ∧
      ∀ count ms, some cycle = some ms → ¬InOrder ms.val count := by
  have forward : Imports cycle.val 1 0 := ⟨⟨1#usize, 0#usize⟩, by simp [cycle, short], rfl, rfl⟩
  have back : DependsOn cycle.val 0 1 := .single ⟨⟨0#usize, 1#usize⟩, by simp [cycle, short], rfl, rfl⟩
  exact ⟨forward, back, fun count ms e => by cases e; exact cycle_is_not_in_order _ _ _ _ forward back⟩

/-- 0番の変更で、間接に依存する2番が選ばれる。`mark_dependents_spec` から `selectsOnlyDependents` までの前提を満たす。 -/
theorem importersSelected_satisfiable :
    InOrder chain.val nothing.val.length ∧ Unselected nothing ∧ Changed firstChanged.val 0 ∧
      DependsOn chain.val 2 0 ∧
        dependents.mark_dependents firstChanged chain nothing ⦃ r => On r 0 ∧ On r 2 ∧ ¬On r 3 ⦄ := by
  refine ⟨chain_in_order, nothing_unselected, first_changed, chain_depends, ?_⟩
  apply WP.spec_mono (mark_dependents_spec firstChanged chain nothing chain_in_order)
  rintro r ⟨_, ron⟩
  refine ⟨(ron 0 (by simp [nothing, short])).mpr ⟨0, Or.inr first_changed, .refl⟩,
    (ron 2 (by simp [nothing, short])).mpr ⟨0, Or.inr first_changed, chain_depends⟩, fun on => ?_⟩
  obtain ⟨j, h | h, path⟩ := (ron 3 (by simp [nothing, short])).mp on
  · exact nothing_unselected j h
  · rcases (depends_on_iff _ _ _).mp path with rfl | ⟨c, ⟨m, hm, ha, _⟩, _⟩
    · obtain ⟨m, hm, e⟩ := h
      simp [firstChanged, short] at hm
      simp [hm] at e
    · simp [chain, short] at hm
      rcases hm with rfl | rfl <;> simp at ha

/-- モデルに関係のない変更だけの一覧がある。 -/
theorem noModelChangeSelectsNone_satisfiable :
    ∃ changed : Slice ChangedPath, changed.val ≠ [] ∧ ∀ i, ¬Changed changed.val i :=
  ⟨short [.Unrelated] (by simp), by simp [short], by simp [Changed, short]⟩

/-- 変更を増やした一覧がある。 -/
theorem mark_dependents_monotone_satisfiable :
    ∃ changed more : Slice ChangedPath, (∀ i, Changed changed.val i → Changed more.val i) ∧
      Changed more.val 0 ∧ ¬Changed changed.val 0 :=
  ⟨short [] (by simp), firstChanged, by simp [Changed, short], first_changed, by simp [Changed, short]⟩

/-- `a.qnt` は `.qnt` で終わる。 -/
theorem qntIsNeverUnrelated_satisfiable : ∃ path : Slice Std.U8, EndsWith path.val QntBytes := by
  refine ⟨Slice.from (97#u8 :: QntBytes) (by simp [QntBytes]; scalar_tac), by simp [QntBytes], ?_⟩
  refine ⟨by simp, by simp, by simp [QntBytes], fun i ht hp hi => ?_⟩
  match i with
  | 0 | 1 | 2 | 3 => simp [QntBytes]
  | n + 4 => simp [QntBytes] at hi

private theorem forall_take_succ_satisfiable : ∃ (l : List Nat) (n : Nat), n < l.length := ⟨[0], 0, by simp⟩

private theorem full_of_not_dependents_satisfiable : ∃ s : VerifyScope, s ≠ .Dependents := ⟨.Full .NoBase, by simp⟩

private theorem update_true_spec_satisfiable : ∃ (selected : Slice Bool) (i : Std.Usize), i.val < selected.length :=
  ⟨nothing, 0#usize, by simp [nothing, short]⟩

end fraktory_tool_decision.QuintChanges
