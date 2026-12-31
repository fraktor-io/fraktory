import FraktoryVerification.Generated.FraktoryToolDecision
import FraktoryVerification.Tooling.Gate
open Aeneas Aeneas.Std Result

/-!
`.qnt` の変異検査（`cargo xtask mutate-model` と `cargo xtask mutate-model-changes` の
`fraktory_tool_decision::mutate_model`）の判断の証明。

翻訳元の Quint のモデルは、変異の判定と CI の判断の `models/tooling/mutate_model.qnt` と、動的シャーディングの
`models/tooling/mutate_model_shard.qnt` で、定理の名前はその不変条件の名前に合わせる。各定理の `Quint:` の行が、対応する
不変条件を指す。

`models/tooling/mutate_model.qnt`:

| Quint の不変条件 | 定理 |
| --- | --- |
| `rejectedNeedsSameInvariants` | `rejectedNeedsSameInvariants` |
| `rejectedNeedsMbtMismatch` | `rejectedNeedsMbtMismatch` |
| `matchingMutantIsRejected` | `matchingMutantIsRejected` |
| `controlsAreNotRejected` | `controlsAreNotRejected`、`selfCheckCatchesAnyFailureJudge` |
| `noBaseRuns` | `noBaseRuns` |
| `requiredChangeRuns` | `requiredChangeRuns` |
| `skipNeedsNoRelevantChange` | `skipNeedsNoRelevantChange` |
| `relatedDefinitionsRun` | `relatedDefinitionsRun`（イベントは取り出した `same` で判定） |
| `unchangedPullRequestSkips` | 証明しない（イベントの名前のバイトの中身を見るので、MBT と proptest で確かめる） |
| `replacementHitsExactlyOnce` | 証明しない（`Occurrence::of` の数え方は MBT と proptest で確かめる。ここでは panic しないことだけ） |

`models/tooling/mutate_model_shard.qnt`:

| Quint の不変条件 | 定理 |
| --- | --- |
| `shardPartitionAndOrderValid` | `shardPartitionAndOrderValid`（有効シャード数・範囲内割当・順序保存・非スキップ性。補助定理 `shard_for_item_covers_all`、`item_in_shard_unique`、`next_item_in_shard_ordered`、`next_item_in_shard_no_skip`） |
| `shardGateAntiSkip` | `shardGateAntiSkip`（補助別名 `mutate_model_gate_anti_skip`） |

Quint には panic が無いので、「どの入力でも panic しない」は Lean だけで示す（`*_no_panic` と各 `*_spec`）。
cargo test の出力を読む `MismatchAt::read` も、panic しないことだけをここで示す。読み方が `mutate-model.mjs` の
正規表現と同じであることは、`crates/fraktory-tool-decision/tests/mutate_model_oracles.rs` が node で確かめる。

拒否できたと数える条件（`Rejects`）は、Rust の関数を参照せずに、`mutate_model.qnt` の `rejectedBy` を写してここに
直接書く。Rust の側を壊すと証明が落ちるようにするためである。
-/

namespace fraktory_tool_decision.MutateModel

open mutate_model.judge mutate_model.verdict mutate_model.mbt mutate_model.mbt_verdict mutate_model.mismatch
open mutate_model.expectation

/-- 宣言どおりに食い違った MBT。 -/
def Declared (e : Expectation) : Mbt := .Diverged { action := some e.action, item := some e.item }

/-- `mutate_model.qnt` の `rejectedBy`。不変条件ごとの違反の回数が宣言と一致し、MBT が宣言した action と項目で
最初に食い違った。 -/
def Rejects (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation) : Prop :=
  violated.val = declared.val ∧ mbt = Declared e

/-- 判定から「拒否できたか」までを1つにした関数。xtask は `judge` の結果に `rejected` を呼ぶ。 -/
def rejectedBy (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation) : Result Bool := do
  let v ← judge violated declared mbt e
  Verdict.rejected v

theorem take_succ_of_lt {α : Type} (l : List α) (n : Nat) (h : n < l.length) :
    l.take (n + 1) = l.take n ++ [l[n]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h]
  rfl

/-! ### 違反の回数の比べ方

非形式の筋: `same_counts` は長さが違えば `false`、同じなら添字の小さい方から1つずつ比べ、違えば `false`、最後まで
同じなら `true` を返す。ループの不変条件は「`index` より前が等しい」。違う要素を見つけたなら、その添字で2つの
列は違う。最後まで進んだなら、前置きが列全体なので2つの列は等しい。 -/

theorem same_counts_loop_spec (left right : Slice Std.U32) (index : Std.Usize) (hlen : left.length = right.length)
    (h : index.val ≤ left.length) (hpre : left.val.take index.val = right.val.take index.val) :
    same_counts_loop left right index ⦃ r => r = true ↔ left.val = right.val ⦄ := by
  unfold same_counts_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => left.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ left.length ∧ left.val.take i.val = right.val.take i.val)
  · rintro i ⟨hi, hipre⟩
    unfold same_counts_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      split
      · rename_i hxy
        simp only [WP.spec_ok, reduceCtorEq, false_iff]
        intro hlr
        have heq : x = y := by simp only [hx, hy, hlr]
        simp [heq] at hxy
      · rename_i hxy
        have hxy' : x = y := UScalar.eq_of_val_eq (by simpa using hxy)
        step as ⟨ i', hi' ⟩
        have hti : left.val.take i'.val = right.val.take i'.val := by
          rw [hi', take_succ_of_lt _ _ (by scalar_tac), take_succ_of_lt _ _ (by scalar_tac), hipre, ← hx, ← hy, hxy']
        refine ⟨by scalar_tac, hti, by scalar_tac⟩
    · rename_i hge
      have hil : i.val = left.length := by scalar_tac
      simp only [WP.spec_ok, true_iff]
      have e := hipre
      rw [hil, List.take_of_length_le (le_of_eq rfl), hlen, List.take_of_length_le (le_of_eq rfl)] at e
      exact e
  · exact ⟨h, hpre⟩

/-- `same_counts` は panic せず、2つの列が等しいときだけ `true` を返す。 -/
@[step]
theorem same_counts_spec (left right : Slice Std.U32) :
    same_counts left right ⦃ r => r = true ↔ left.val = right.val ⦄ := by
  unfold same_counts
  dsimp only
  split
  · rename_i hne
    simp only [WP.spec_ok, reduceCtorEq, false_iff]
    intro heq
    have hlen : left.len = right.len := by simp [Slice.len, heq]
    simp [hlen] at hne
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, not_not] at heq
    have hlen : left.length = right.length := by simpa using congrArg UScalar.val heq
    exact same_counts_loop_spec left right 0#usize hlen (by simp) (by simp)

/-- `names` は、観測した名前が宣言の名前と同じときだけ `true` を返す。 -/
@[step]
theorem names_spec (observed : Option Std.Usize) (declared : Std.Usize) :
    names observed declared ⦃ r => r = true ↔ observed = some declared ⦄ := by
  unfold names
  cases observed <;> simp

/-- `mbt_verdict` は、MBT が宣言どおりに食い違ったときだけ `Matched` を返す。 -/
@[step]
theorem mbt_verdict_spec (mbt : Mbt) (e : Expectation) :
    mbt_verdict mbt e ⦃ v => v = .Matched ↔ mbt = Declared e ⦄ := by
  unfold mbt_verdict
  cases mbt with
  | Passed => simp [Declared]
  | Unreadable => simp [Declared]
  | Diverged m =>
    obtain ⟨a, i⟩ := m
    step*
    all_goals agrind [Declared]

/-- `judge` は panic せず、違反の回数が一致することと、MBT が宣言どおりに食い違ったことを、それぞれ報告する。 -/
@[step]
theorem judge_spec (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation) :
    judge violated declared mbt e ⦃ v =>
      (v.invariants_match = true ↔ violated.val = declared.val) ∧ (v.mbt = .Matched ↔ mbt = Declared e) ⦄ := by
  unfold judge
  step*

/-- `rejected` は、2つの部分がどちらも一致したときだけ `true` を返す。 -/
@[step]
theorem rejected_spec (v : Verdict) :
    Verdict.rejected v ⦃ r => r = true ↔ v.invariants_match = true ∧ v.mbt = .Matched ⦄ := by
  unfold Verdict.rejected
  obtain ⟨b, m⟩ := v
  cases b <;> cases m <;> simp

/-- 拒否できたと判定するのは、`Rejects` が成り立つときだけで、成り立つときは必ずそう判定する。 -/
theorem rejectedBy_spec (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation) :
    rejectedBy violated declared mbt e ⦃ r => r = true ↔ Rejects violated declared mbt e ⦄ := by
  unfold rejectedBy Rejects
  step*

/-- `judge` はどの入力でも panic しない。 -/
theorem judge_no_panic (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation) :
    judge violated declared mbt e ⦃ _ => True ⦄ :=
  WP.spec_mono (judge_spec violated declared mbt e) (fun _ _ => trivial)

/-- 違反した不変条件の集合が宣言と一致しなければ、拒否できたと数えない。

Quint: `models/tooling/mutate_model.qnt` の `rejectedNeedsSameInvariants` -/
theorem rejectedNeedsSameInvariants (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation)
    (h : violated.val ≠ declared.val) : rejectedBy violated declared mbt e ⦃ r => r = false ⦄ := by
  apply WP.spec_mono (rejectedBy_spec violated declared mbt e)
  intro r hr
  cases r
  · rfl
  · exact absurd (hr.mp rfl).1 h

/-- MBT が通ったか、食い違いを読めないか、宣言と違う action か項目で食い違ったなら、拒否できたと数えない。

Quint: `models/tooling/mutate_model.qnt` の `rejectedNeedsMbtMismatch` -/
theorem rejectedNeedsMbtMismatch (violated declared : Slice Std.U32) (mbt : Mbt) (e : Expectation)
    (h : mbt ≠ Declared e) : rejectedBy violated declared mbt e ⦃ r => r = false ⦄ := by
  apply WP.spec_mono (rejectedBy_spec violated declared mbt e)
  intro r hr
  cases r
  · rfl
  · exact absurd (hr.mp rfl).2 h

/-- 違反の集合と MBT の食い違いがどちらも宣言と一致すれば、拒否できたと数える。判定は「拒否しない」に退化して
いない。

Quint: `models/tooling/mutate_model.qnt` の `matchingMutantIsRejected` -/
theorem matchingMutantIsRejected (violated declared : Slice Std.U32) (e : Expectation)
    (h : violated.val = declared.val) : rejectedBy violated declared (Declared e) e ⦃ r => r = true ⦄ := by
  apply WP.spec_mono (rejectedBy_spec violated declared (Declared e) e)
  intro r hr
  exact hr.mpr ⟨h, rfl⟩

/-! ### 自己検査の対照

非形式の筋: 対照1は宣言の項目だけを別の項目に替える（`other_item`）。拒否できた変異の観測は、宣言どおりの
`Declared e` なので、項目の違う宣言とは一致せず、`rejectedNeedsMbtMismatch` から拒否されない。対照2 は宣言の
不変条件を1つ抜くので、回数の列が観測と違い、`rejectedNeedsSameInvariants` から拒否されない。
一方、宣言を見ずに「MBT が落ちれば拒否」と数える判定（`anyFailureRejects`）は、対照でも拒否してしまうので、
自己検査が失敗を報告する。 -/

/-- `other_item` は panic せず、action を保ったまま、宣言と違う項目を返す。 -/
@[step]
theorem other_item_spec (e : Expectation) :
    Expectation.other_item e ⦃ c => c.action = e.action ∧ c.item ≠ e.item ⦄ := by
  unfold Expectation.other_item
  obtain ⟨a, i⟩ := e
  step*

theorem declared_injective (e c : Expectation) (h : c.item ≠ e.item) : Declared e ≠ Declared c := by
  intro heq
  simp only [Declared, Mbt.Diverged.injEq, Mismatch.mk.injEq, Option.some.injEq] at heq
  exact h heq.2.symm

/-- 対照1。拒否できた変異の観測で、宣言の項目だけを替えると、拒否できたと判定されない。 -/
theorem controlItemIsNotRejected (violated declared : Slice Std.U32) (e c : Expectation) (hitem : c.item ≠ e.item) :
    rejectedBy violated declared (Declared e) c ⦃ r => r = false ⦄ :=
  rejectedNeedsMbtMismatch violated declared (Declared e) c (declared_injective e c hitem)

/-- 対照2。拒否できた変異の観測で、宣言の不変条件の回数を替えると、拒否できたと判定されない。 -/
theorem controlDropIsNotRejected (violated declared fewer : Slice Std.U32) (e : Expectation)
    (hrej : Rejects violated declared (Declared e) e) (hfewer : fewer.val ≠ declared.val) :
    rejectedBy violated fewer (Declared e) e ⦃ r => r = false ⦄ := by
  apply rejectedNeedsSameInvariants
  rw [hrej.1]
  exact fun h => hfewer h.symm

/-- 拒否できた変異の観測で、宣言を対照1（項目を替える）か対照2（不変条件を1つ抜く）に替えると、拒否できたと
判定されない。

Quint: `models/tooling/mutate_model.qnt` の `controlsAreNotRejected` -/
theorem controlsAreNotRejected (violated declared fewer : Slice Std.U32) (e c : Expectation)
    (hrej : Rejects violated declared (Declared e) e) (hitem : c.item ≠ e.item)
    (hfewer : fewer.val ≠ declared.val) :
    rejectedBy violated declared (Declared e) c ⦃ r => r = false ⦄ ∧
      rejectedBy violated fewer (Declared e) e ⦃ r => r = false ⦄ :=
  ⟨controlItemIsNotRejected violated declared e c hitem, controlDropIsNotRejected violated declared fewer e hrej hfewer⟩

/-- MBT が落ちれば拒否できたと数える判定。fraktor-rs #969 が戒めた退化で、宣言を見ない。 -/
def anyFailureRejects (_violated _declared : Slice Std.U32) (mbt : Mbt) (_e : Expectation) : Bool :=
  match mbt with
  | .Passed => false
  | _ => true

/-- MBT が宣言どおりに食い違った観測で、判定が `anyFailureRejects` に退化していれば、対照1 でも拒否できたと数えて
自己検査が失敗を報告し、退化していない今の判定は対照1 を拒否しない。 -/
theorem selfCheckCatchesAnyFailureJudge (violated declared : Slice Std.U32) (e : Expectation) :
    anyFailureRejects violated declared (Declared e) e = true ∧
      Expectation.other_item e ⦃ c =>
        anyFailureRejects violated declared (Declared e) c = true ∧
          rejectedBy violated declared (Declared e) c ⦃ r => r = false ⦄ ⦄ := by
  refine ⟨rfl, ?_⟩
  apply WP.spec_mono (other_item_spec e)
  intro c ⟨_, hitem⟩
  exact ⟨rfl, controlItemIsNotRejected violated declared e c hitem⟩

/-! ### 置き換えの数え方と、cargo test の出力の読み方

どの関数も、添字の読み出しの前に、ループの条件か `holds_at` が `true` のときの「`at + 長さ ≤ len`」で範囲を
確かめている。足し算は、長さ以下であることを確かめてから行う。測度は「終わり − 添字」で、各手で減る。 -/

open mutate_model.occurrence mutate_model.mismatch_at gate.bytes

/-- `Occurrence::of` のループは panic しない。数えた回数は、読んだ位置を超えない。 -/
@[step]
theorem of_loop_spec (text needle : Slice Std.U8) (count «first» «at» : Std.Usize) (hn : 0 < needle.length)
    (hc : count.val ≤ «at».val) (ha : «at».val ≤ text.length) :
    Occurrence.of_loop text needle count «first» «at» ⦃ _ => True ⦄ := by
  unfold Occurrence.of_loop
  apply loop.spec_decr_nat (fun (p : Std.Usize × Std.Usize × Std.Usize) => text.length - p.2.2.val)
    (fun (p : Std.Usize × Std.Usize × Std.Usize) => p.1.val ≤ p.2.2.val ∧ p.2.2.val ≤ text.length)
  · rintro ⟨c, f, a⟩ ⟨hc', ha'⟩
    dsimp only at hc' ha'
    unfold Occurrence.of_loop.body
    step*
    have := b_post (by assumption)
    split <;> (step*; scalar_tac)
  · exact ⟨hc, ha⟩

/-- `Occurrence::of` は、どの文と置き換え元でも panic しない。 -/
theorem of_no_panic (text needle : Slice Std.U8) : Occurrence.of text needle ⦃ _ => True ⦄ := by
  unfold Occurrence.of
  step*

/-- `find_loop` は panic せず、見つけた位置は `from` 以上で、そこから型の長さが `end` 以内に収まる。 -/
@[step]
theorem find_loop_spec (text pattern : Slice Std.U8) («end» «from» : Std.Usize) (h : «end».val ≤ text.length) :
    find_loop text pattern «end» «from» ⦃ o => ∀ a, o = some a →
      «from».val ≤ a.val ∧ a.val + pattern.length ≤ «end».val ⦄ := by
  unfold find_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => «end».val - i.val) (fun (i : Std.Usize) => «from».val ≤ i.val)
  · intro i hi
    unfold find_loop.body
    step*
  · exact le_refl _

/-- `find` は panic せず、見つけた位置は `from` 以上で、そこから型の長さが範囲に収まる。 -/
@[step]
theorem find_spec (text : Slice Std.U8) («from» «end» : Std.Usize) (pattern : Slice Std.U8) :
    find text «from» «end» pattern ⦃ o => ∀ a, o = some a →
      «from».val ≤ a.val ∧ a.val + pattern.length ≤ «end».val ∧ a.val + pattern.length ≤ text.length ⦄ := by
  unfold find
  dsimp only
  split <;> step*

/-- `identifier_start` と `identifier_byte` は panic しない。 -/
@[step]
theorem identifier_start_spec (byte : Std.U8) : identifier_start byte ⦃ _ => True ⦄ := by
  unfold identifier_start
  step*

@[step]
theorem identifier_byte_spec (byte : Std.U8) : identifier_byte byte ⦃ _ => True ⦄ := by
  unfold identifier_byte
  step*

/-- `identifier_end_loop` は panic せず、`at` 以上 `end` 以下の位置を返す。 -/
@[step]
theorem identifier_end_loop_spec (text : Slice Std.U8) («end» «at» : Std.Usize) (h : «end».val ≤ text.length)
    (ha : «at».val ≤ «end».val) :
    identifier_end_loop text «end» «at» ⦃ r => «at».val ≤ r.val ∧ r.val ≤ «end».val ⦄ := by
  unfold identifier_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => «end».val - i.val)
    (fun (i : Std.Usize) => «at».val ≤ i.val ∧ i.val ≤ «end».val)
  · intro i hi
    unfold identifier_end_loop.body
    step*
  · exact ⟨le_refl _, ha⟩

/-- `identifier_end` は panic せず、`start` 以上で、`start` が終わり（`end` と長さの小さい方）以下なら終わり以下の
位置を返す。 -/
@[step]
theorem identifier_end_spec (text : Slice Std.U8) (start «end» : Std.Usize) :
    identifier_end text start «end» ⦃ r => start.val ≤ r.val ∧
      (start.val ≤ «end».val → start.val ≤ text.length → r.val ≤ «end».val ∧ r.val ≤ text.length) ⦄ := by
  unfold identifier_end
  dsimp only
  split <;> step*

/-- `find_marker` は panic せず、見つけた目印の後ろの位置は範囲に収まる。 -/
@[step]
theorem find_marker_spec (output : Slice Std.U8) («from» : Std.Usize) :
    find_marker output «from» ⦃ o => ∀ a s, o = some (a, s) →
      «from».val ≤ a.val ∧ s.val = a.val + PARSE_MARKER.length ∧ s.val ≤ output.length ⦄ := by
  unfold find_marker
  step*

/-- `find_action_taken` は panic せず、見つけた `Action taken: ` の後ろの位置は `end` 以下。 -/
@[step]
theorem find_action_taken_spec (output : Slice Std.U8) («from» «end» : Std.Usize) :
    find_action_taken output «from» «end» ⦃ o => ∀ a s, o = some (a, s) →
      «from».val ≤ a.val ∧ a.val < s.val ∧ s.val ≤ «end».val ∧ s.val ≤ output.length ⦄ := by
  unfold find_action_taken
  step*
  have hfound := o_post _ (by assumption)
  simp [ACTION_TAKEN] at hfound i1_post ⊢
  scalar_tac

/-- `marker_at` は panic せず、見つけた目印の後ろに action の名前が置ける。 -/
@[step]
theorem marker_at_spec (output : Slice Std.U8) :
    marker_at output ⦃ o => ∀ a, o = some a → a.val + PARSE_MARKER.length ≤ output.length ⦄ := by
  unfold marker_at marker_at_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => output.length - i.val) (fun (_ : Std.Usize) => True)
  · intro i _
    unfold marker_at_loop.body
    step*
    obtain ⟨a, s⟩ := p
    have hfound := o_post a s (by assumption)
    simp [PARSE_MARKER] at hfound
    step*
  · trivial

/-- `last_action_loop` は、`end` が長さ以下なら panic しない。 -/
@[step]
theorem last_action_loop_spec (output : Slice Std.U8) («end» : Std.Usize) (found : Bool) (ls le f : Std.Usize)
    (_h : «end».val ≤ output.length) :
    last_action_loop output «end» found ls le f ⦃ _ => True ⦄ := by
  unfold last_action_loop
  apply loop.spec_decr_nat (fun (p : Bool × Std.Usize × Std.Usize × Std.Usize) => «end».val - p.2.2.2.val)
    (fun (_ : Bool × Std.Usize × Std.Usize × Std.Usize) => True)
  · rintro ⟨found', ls', le', f'⟩ _
    unfold last_action_loop.body
    step*
    obtain ⟨a, s⟩ := p
    have hfound := o_post a s (by assumption)
    step*
  · trivial

/-- `last_action` は、`end` が長さ以下なら panic しない。 -/
@[step]
theorem last_action_spec (output : Slice Std.U8) («end» : Std.Usize) (h : «end».val ≤ output.length) :
    last_action output «end» ⦃ _ => True ⦄ := by
  unfold last_action
  step*

/-- `terminator_len` は panic せず、0 か、`at` から数えて範囲に収まる長さを返す。 -/
@[step]
theorem terminator_len_spec (output : Slice Std.U8) («at» : Std.Usize) :
    terminator_len output «at» ⦃ n => n.val = 0 ∨ «at».val + n.val ≤ output.length ⦄ := by
  unfold terminator_len
  step*
  simp [GENERAL_PUNCTUATION] at *
  scalar_tac

/-- `space_len` は panic せず、0 か、`at` から数えて範囲に収まる長さを返す。 -/
@[step]
theorem space_len_spec (output : Slice Std.U8) («at» : Std.Usize) :
    space_len output «at» ⦃ n => n.val = 0 ∨ «at».val + n.val ≤ output.length ⦄ := by
  unfold space_len
  step*
  all_goals
    (simp [NO_BREAK_SPACE, OGHAM_SPACE_MARK, MEDIUM_MATHEMATICAL_SPACE, IDEOGRAPHIC_SPACE, BYTE_ORDER_MARK,
      GENERAL_PUNCTUATION] at *; scalar_tac)

/-- `skip_spaces` は panic せず、`at` 以上の位置を返し、`at` が長さ以下なら長さ以下の位置を返す。 -/
@[step]
theorem skip_spaces_spec (output : Slice Std.U8) («at» : Std.Usize) :
    skip_spaces output «at» ⦃ r => «at».val ≤ r.val ∧ («at».val ≤ output.length → r.val ≤ output.length) ⦄ := by
  unfold skip_spaces skip_spaces_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => output.length - i.val)
    (fun (i : Std.Usize) => «at».val ≤ i.val ∧ («at».val ≤ output.length → i.val ≤ output.length))
  · intro i hi
    unfold skip_spaces_loop.body
    step*
    rcases len_post with h0 | hle <;> scalar_tac
  · simp

/-- `next_line` は panic せず、見つけた次の行の位置は `from` より後で、長さ以下。 -/
@[step]
theorem next_line_spec (output : Slice Std.U8) («from» : Std.Usize) :
    next_line output «from» ⦃ o => ∀ n, o = some n → «from».val < n.val ∧ n.val ≤ output.length ⦄ := by
  unfold next_line next_line_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => output.length - i.val) (fun (i : Std.Usize) => «from».val ≤ i.val)
  · intro i hi
    unfold next_line_loop.body
    step*
    rcases len_post with h0 | hle
    · scalar_tac
    · intro n hn
      cases hn
      scalar_tac
  · simp

/-- `field_at` は panic しない。 -/
@[step]
theorem field_at_spec (output : Slice Std.U8) (line : Std.Usize) : field_at output line ⦃ _ => True ⦄ := by
  unfold field_at
  step*

/-- `first_field` は panic しない。 -/
@[step]
theorem first_field_spec (output : Slice Std.U8) («from» : Std.Usize) : first_field output «from» ⦃ _ => True ⦄ := by
  unfold first_field first_field_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => output.length + 1 - i.val) (fun (_ : Std.Usize) => True)
  · intro i _
    unfold first_field_loop.body
    step*
  · trivial

/-- `MismatchAt::read` は、どの出力でも panic しない。 -/
theorem read_no_panic (output : Slice Std.U8) : MismatchAt.read output ⦃ _ => True ⦄ := by
  unfold MismatchAt.read
  step*

/-! ### CI で変異検査を走らせるか -/

open mutate_model.changes.decide mutate_model.changes.observations mutate_model.changes.reason
open mutate_model.changes.step mutate_model.changes.need mutate_model.changes.relevant

/-- `base` が空か `0`（ASCII 48）だけからなる。 -/
def EmptyOrZeros (base : Slice Std.U8) : Prop :=
  ∀ i : Nat, (h : i < base.length) → base.val[i] = 48#u8

/-- `names_commit_loop` は panic せず、`base` が空か `0` だけのときだけ `false` を返す。 -/
theorem names_commit_loop_spec (base : Slice Std.U8) (index : Std.Usize)
    (h : index.val ≤ base.length)
    (hpre : ∀ j : Nat, (hj : j < index.val) → base.val[j]'(by scalar_tac) = 48#u8) :
    names_commit_loop base index ⦃ r => r = false ↔ EmptyOrZeros base ⦄ := by
  unfold names_commit_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => base.length - i.val)
    (fun (i : Std.Usize) => ∃ (hi : i.val ≤ base.length), ∀ j : Nat, (hj : j < i.val) → base.val[j]'(by scalar_tac) = 48#u8)
  · rintro i ⟨hi, hipre⟩
    unfold names_commit_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ b, hb ⟩
      split
      · rename_i hne
        simp only [WP.spec_ok, reduceCtorEq, false_iff]
        intro hall
        have h48 := hall i.val (by scalar_tac)
        have hb48 : b = 48#u8 := by simpa [hb] using h48
        simp [hb48] at hne
      · rename_i heq
        have hb48 : b = 48#u8 := UScalar.eq_of_val_eq (by simpa using heq)
        step as ⟨ i', hi' ⟩
        refine ⟨⟨by scalar_tac, ?_⟩, by scalar_tac⟩
        intro j hj
        by_cases hji : j < i.val
        · exact hipre j hji
        · have hjeq : j = i.val := by scalar_tac
          subst hjeq
          simpa [hb] using hb48
    · rename_i hge
      have hil : i.val = base.length := by scalar_tac
      simp only [WP.spec_ok, true_iff]
      intro j hj
      exact hipre j (by scalar_tac)
  · exact ⟨h, hpre⟩

/-- `names_commit` は panic せず、`base` が空か `0` だけのときだけ `false` を返す。 -/
@[step]
theorem names_commit_spec (base : Slice Std.U8) :
    names_commit base ⦃ r => r = false ↔ EmptyOrZeros base ⦄ :=
  names_commit_loop_spec base 0#usize (by simp) (by intro j hj; scalar_tac)

@[step]
theorem same_spec (text expected : Slice Std.U8) : same text expected ⦃ _ => True ⦄ := by
  unfold same
  step*

/-- 求めたものが、まだ観測していないものである。xtask は観測を1つずつ埋めるので、`decide` を呼ぶループは
観測の項目の数（2）以内で止まる。 -/
def NotObserved (o : Observations) : Need → Prop
  | .BaseIsCommit => o.base_is_commit = none
  | .RelevantChange => o.relevant_change = none

/-- `decide` はどの入力でも panic せず、求めるのはまだ観測していないものだけ。 -/
theorem decide_observe_spec (event base : Slice Std.U8) (o : Observations) :
    mutate_model.changes.decide.decide event base o ⦃ s => ∀ n, s = .Observe n → NotObserved o n ⦄ := by
  unfold mutate_model.changes.decide.decide
  obtain ⟨c, r⟩ := o
  step*
  all_goals (cases c <;> cases r <;> simp [NotObserved, *])

/-- 比べられる base が無い（`base` が空か `0` だけ、または `base_is_commit = some false`）なら、
追加の観測を求めずに終了し、`Reason.runs` は `ok true` を返す。

Quint: `models/tooling/mutate_model.qnt` の `noBaseRuns` -/
theorem noBaseRuns (event base : Slice Std.U8) (o : Observations)
    (h : EmptyOrZeros base ∨ o.base_is_commit = some false) :
    mutate_model.changes.decide.decide event base o ⦃ s => ∃ r, s = .Finish r ∧ Reason.runs r = ok true ⦄ := by
  unfold mutate_model.changes.decide.decide
  obtain ⟨c, r⟩ := o
  step*
  all_goals (
    rcases h with hzero | hnot
    · simp [Reason.runs, *]
    · cases c <;> simp [Reason.runs, *]
  )

/-- 飛ばすのは、`base` が空でも `0` だけでもなく、コミットであることを観測し、関係するファイルが変わっていないことを観測したときだけ。

Quint: `models/tooling/mutate_model.qnt` の `skipNeedsNoRelevantChange` -/
theorem skipNeedsNoRelevantChange (event base : Slice Std.U8) (o : Observations) :
    mutate_model.changes.decide.decide event base o ⦃ s => ∀ r, s = .Finish r → Reason.runs r = ok false →
      ¬ EmptyOrZeros base ∧ o.base_is_commit = some true ∧ o.relevant_change = some false ⦄ := by
  unfold mutate_model.changes.decide.decide
  obtain ⟨c, r⟩ := o
  step*
  all_goals (cases c <;> cases r <;> simp [Reason.runs, *])

@[step]
theorem under_range_spec (path : Slice Std.U8) (start stop : Std.Usize) (targets : Slice Std.U8)
    (first last : Std.Usize) : under_range path start stop targets first last ⦃ _ => True ⦄ := by
  unfold under_range
  step*

@[step]
theorem under_spec (path : Slice Std.U8) (start «end» : Std.Usize) (prefix_ : Slice Std.U8) :
    under path start «end» prefix_ ⦃ _ => True ⦄ := by
  unfold under
  step*

@[step]
theorem common_spec (path : Slice Std.U8) (start stop : Std.Usize) : common path start stop ⦃ _ => True ⦄ := by
  unfold common
  step*

@[step]
theorem path_end_spec (changed : Slice Std.U8) (start : Std.Usize) (h : start.val ≤ changed.length) :
    path_end changed start ⦃ e => start.val ≤ e.val ∧ e.val ≤ changed.length ⦄ := by
  unfold path_end path_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => changed.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ i.val ≤ changed.length)
  · intro i hi
    unfold path_end_loop.body
    step*
  · exact ⟨le_refl _, h⟩

/-- NUL 区切りの一覧に条件を満たす項目がある。末尾の NUL は省略できる。 -/
inductive HasPath (xs : Slice Std.U8) (P : Std.Usize → Std.Usize → Prop) : Std.Usize → Prop where
  | here {i e} : i < Slice.len xs → path_end xs i = ok e → P i e → HasPath xs P i
  | later {i e j : Std.Usize} : i < Slice.len xs → path_end xs i = ok e → e < Slice.len xs →
      j.val = e.val + 1 → HasPath xs P j → HasPath xs P i

/-- 計算の結果が既に分かっているとき、事後条件にその等式を残す。 -/
private theorem withResult {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ r => P r ⦄) :
    x ⦃ r => (∀ a, x = ok a → r = a) ∧ P r ⦄ := by
  by_cases hx : ∃ a, x = ok a
  · obtain ⟨a, rfl⟩ := hx
    simp_all [WP.spec_ok]
  · apply WP.spec_mono h
    exact fun _ hr => ⟨fun a ha => False.elim (hx ⟨a, ha⟩), hr⟩

open ControlFlow

/-- 変更一覧と対象一覧に共通の走査。先頭が一致しなければ、残りに一致があることを保つ。 -/
private theorem scan_spec (xs : Slice Std.U8) (test : Std.Usize → Std.Usize → Result Bool)
    (P : Std.Usize → Std.Usize → Prop)
    (check : ∀ i e, i.val ≤ e.val → e.val ≤ xs.length → test i e ⦃ b => P i e → b = true ⦄) :
    loop (fun i => do
      if i < Slice.len xs then
        let e ← path_end xs i
        let b ← test i e
        if b then ok (done true)
        else if e >= Slice.len xs then ok (done false)
        else
          let j ← e + 1#usize
          ok (cont j)
      else ok (done false)) 0#usize ⦃ b => HasPath xs P 0#usize → b = true ⦄ := by
  apply loop.spec_decr_nat (fun (i : Std.Usize) => xs.length - i.val)
    (fun i => HasPath xs P 0#usize → HasPath xs P i)
  · intro i hi
    split
    · apply WP.spec_bind (withResult (path_end_spec xs i (by scalar_tac)))
      rintro e ⟨he, hle, hlen⟩
      apply WP.spec_bind (check i e hle hlen)
      intro b hb
      split
      · simp_all only [WP.spec_ok, implies_true]
      · rename_i hfalse
        have next : HasPath xs P 0#usize →
            e < Slice.len xs ∧ ∃ j : Std.Usize, j.val = e.val + 1 ∧ HasPath xs P j := by
          intro hit
          cases hi hit with
          | here _ h hp =>
            cases he _ h
            exact False.elim (hfalse (hb hp))
          | later _ h lt add rest =>
            cases he _ h
            exact ⟨lt, _, add, rest⟩
        split
        · simp only [WP.spec_ok]
          intro hit
          have := (next hit).1
          scalar_tac
        · step as ⟨j, hj⟩
          refine ⟨?_, by scalar_tac⟩
          intro hit
          obtain ⟨_, k, hk, hrest⟩ := next hit
          have eq : j = k := UScalar.eq_of_val_eq (by scalar_tac)
          exact eq.symm ▸ hrest
    · simp only [WP.spec_ok]
      intro hit
      cases hi hit <;> contradiction
  · exact id

/-- 空でない対象が変更パスの先頭と一致し、そこで終わるか、次のバイトが / である。 -/
def MatchesTarget (path targets : Slice Std.U8) (i e a b : Nat) : Prop :=
  a < b ∧ Gate.HoldsRangeAt path.val i targets.val a b ∧
    (i + (b - a) = e ∨ (i + (b - a) < e ∧
      ∃ h : i + (b - a) < path.length, path.val[i + (b - a)] = 47#u8))

theorem under_range_exact_spec (path targets : Slice Std.U8) (i e a b : Std.Usize)
    (hi : i.val ≤ e.val) (he : e.val ≤ path.length) :
    under_range path i e targets a b ⦃ r =>
      r = true ↔ MatchesTarget path targets i.val e.val a.val b.val ⦄ := by
  unfold under_range MatchesTarget
  dsimp only
  split
  · scalar_tac
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    exact absurd h.1 (by scalar_tac)
  step as ⟨n, hn⟩
  step as ⟨m, hm⟩
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h | ⟨h, _⟩⟩ <;> scalar_tac
  apply WP.spec_bind (Gate.holds_range_at_exact_spec path i targets a b)
  intro hit hh
  split
  · rename_i yes
    have pref := hh.mp yes
    split
    · simp only [WP.spec_ok, true_iff]
      exact ⟨by scalar_tac, pref, .inl (by scalar_tac)⟩
    step as ⟨j, hj⟩
    split
    · step as ⟨c, hc⟩
      have pos : j.val = i.val + (b.val - a.val) := by scalar_tac
      constructor
      · intro slash
        refine ⟨by scalar_tac, pref, .inr ⟨by scalar_tac, by scalar_tac, ?_⟩⟩
        simpa [hc, pos] using slash
      · rintro ⟨_, _, h | ⟨_, _, slash⟩⟩
        · scalar_tac
        · simpa [hc, pos] using slash
    · scalar_tac
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro h
    exact ‹¬ hit = true› (hh.mpr h.2.1)

/-- 共通の道具、または定義から読み込んだ対象のいずれかに一致する。 -/
def Required (path targets : Slice Std.U8) (i e : Std.Usize) : Prop :=
  common path i e = ok true ∨
  HasPath targets (fun a b => MatchesTarget path targets i.val e.val a.val b.val) 0#usize

theorem relevant_spec (path targets : Slice Std.U8) (i e : Std.Usize) (hi : i.val ≤ e.val)
    (he : e.val ≤ path.length) : relevant path i e targets ⦃ b => Required path targets i e → b = true ⦄ := by
  unfold relevant
  dsimp only
  split
  · scalar_tac
  split
  · scalar_tac
  apply WP.spec_bind (withResult (common_spec _ _ _))
  rintro d ⟨h₃, _⟩
  split
  · simp [WP.spec_ok]
  unfold relevant_loop relevant_loop.body
  apply WP.spec_mono (scan_spec targets (under_range path i e targets)
    (fun a b => MatchesTarget path targets i.val e.val a.val b.val) (by
      intro a b _ _
      apply WP.spec_mono (under_range_exact_spec path targets i e a b hi he)
      exact fun _ hr => hr.mpr))
  intro r h hr
  apply h
  unfold Required at hr
  rcases hr with h | h
  · exact False.elim (by apply ‹¬ d = true›; exact h₃ _ h)
  · exact h

theorem any_relevant_spec (changed targets : Slice Std.U8) :
    any_relevant changed targets ⦃ b => HasPath changed (Required changed targets) 0#usize → b = true ⦄ := by
  unfold any_relevant any_relevant_loop any_relevant_loop.body
  exact scan_spec changed (fun i e => relevant changed i e targets) _ (relevant_spec changed targets)

/-- Quint: `models/tooling/mutate_model.qnt` の `requiredChangeRuns`。
各定義の対象または共通の道具のいずれかに一致する変更があれば、見送りで終わらない。 -/
theorem requiredChangeRuns (event base changed targets : Slice Std.U8)
    (hit : HasPath changed (Required changed targets) 0#usize) :
    any_relevant changed targets ⦃ b =>
      mutate_model.changes.decide.decide event base ⟨some true, some b⟩ ⦃ s =>
        ∃ r, s = .Finish r ∧ Reason.runs r = ok true ⦄ ⦄ := by
  apply WP.spec_mono (any_relevant_spec changed targets)
  intro b hb
  rw [hb hit]
  unfold mutate_model.changes.decide.decide
  step*
  all_goals simp [Reason.runs]

/-- Quint: `models/tooling/mutate_model.qnt` の `relatedDefinitionsRun`。
各定義の対象一覧を任意に取る。PR 以外、比較不能（差分取得失敗を含む）、共通または個別の一致の
どれかなら、その定義を実行する。 -/
theorem relatedDefinitionsRun (event base changed targets : Slice Std.U8) (comparable : Bool)
    (required : same event PULL_REQUEST = ok false ∨ EmptyOrZeros base ∨ comparable = false ∨
      HasPath changed (Required changed targets) 0#usize) :
    any_relevant changed targets ⦃ b =>
      mutate_model.changes.decide.decide event base ⟨some comparable, some b⟩ ⦃ s =>
        ∃ r, s = .Finish r ∧ Reason.runs r = ok true ⦄ ⦄ := by
  apply WP.spec_mono (any_relevant_spec changed targets)
  intro b hb
  rcases required with other | empty | missing | hit
  · unfold mutate_model.changes.decide.decide
    simp [other, bind_ok, WP.spec_ok, Reason.runs]
  · exact noBaseRuns _ _ _ (.inl empty)
  · exact noBaseRuns _ _ _ (.inr (by simp [missing]))
  · rw [hb hit]
    unfold mutate_model.changes.decide.decide
    cases comparable <;> step* <;> simp [Reason.runs]

/-! ### 動的シャーディングと Anti-skip ゲート（`mutate_model::shard`）

`mutate_model::shard` の各判断関数について、全定義被覆・重複ゼロ（一意帰属）・順序不変と決定性・
`parse_shard_count` 境界・Anti-skip 健全性を標準 3 公理のみで証明する。 -/

private theorem spec_exists_ok {α : Type} {r : Result α} {P : α → Prop} (h : r ⦃ P ⦄) :
    ∃ a, r = ok a ∧ P a := by
  cases r with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem parse_bounded_decimal_loop_spec
    (raw : Slice Std.U8) («end» max_value value index : Std.Usize)
    (hend : «end».val ≤ raw.length) (hidx : index.val ≤ «end».val)
    (hval : value.val ≤ max_value.val)
    (hpos : value.val > 0 ∨ (index.val < «end».val ∧ raw.val[index.val]! ≠ 48#u8)) :
    mutate_model.shard.decide.parse_bounded_decimal_loop raw «end» max_value value index ⦃ o =>
      ∀ n, o = some n → 1 ≤ n.val ∧ n.val ≤ max_value.val ⦄ := by
  unfold mutate_model.shard.decide.parse_bounded_decimal_loop
  apply loop.spec_decr_nat
    (fun (p : Std.Usize × Std.Usize) => «end».val - p.2.val)
    (fun (p : Std.Usize × Std.Usize) =>
      p.2.val ≤ «end».val ∧ p.1.val ≤ max_value.val ∧
      (p.1.val > 0 ∨ (p.2.val < «end».val ∧ raw.val[p.2.val]! ≠ 48#u8)))
  · rintro ⟨v, idx⟩ ⟨hidx', hv', hpos'⟩
    unfold mutate_model.shard.decide.parse_bounded_decimal_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt_raw : idx.val < raw.length := by scalar_tac
      step as ⟨ byte, hbyte ⟩
      split
      · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
      · split
        · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
        · step as ⟨ diff, hdiff ⟩
          step as ⟨ digit, hdigit ⟩
          step as ⟨ max_div, hmax_div ⟩
          split
          · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
          · have hmul_bound : v.val * 10 ≤ max_value.val := by scalar_tac
            step as ⟨ shifted, hshifted ⟩
            step as ⟨ rem, hrem ⟩
            split
            · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
            · step as ⟨ v1, hv1 ⟩
              step as ⟨ idx1, hidx1 ⟩
              refine ⟨by scalar_tac, by scalar_tac, Or.inl ?_, by scalar_tac⟩
              rcases hpos' with hvpos | ⟨_, hne48⟩
              · scalar_tac
              · have hbyte_eq : byte = raw.val[idx.val]! := by
                  rw [hbyte, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_raw, Option.getD_some]
                have hbyte_ne : byte.val ≠ 48 := by
                  intro h48
                  apply hne48
                  rw [← hbyte_eq]
                  exact UScalar.eq_of_val_eq h48
                scalar_tac
    · rename_i hge
      simp only [WP.spec_ok]
      intro n hn
      injection hn with hvn
      subst hvn
      rcases hpos' with hvpos | ⟨hlt, _⟩
      · exact ⟨hvpos, hv'⟩
      · exact absurd hlt (by scalar_tac)
  · exact ⟨hidx, hval, hpos⟩

@[step]
private theorem parse_bounded_decimal_spec
    (raw : Slice Std.U8) (start «end» : Std.Usize) (allow_zero : Bool) (max_value : Std.Usize) :
    mutate_model.shard.decide.parse_bounded_decimal raw start «end» allow_zero max_value ⦃ o =>
      ∀ n, o = some n → n.val ≤ max_value.val ∧ (allow_zero = false → 1 ≤ n.val) ⦄ := by
  unfold mutate_model.shard.decide.parse_bounded_decimal
  split
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
  · dsimp only
    split
    · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
    · have hlt_raw : start.val < raw.length := by scalar_tac
      step as ⟨ b0, hb0 ⟩
      split
      · cases allow_zero
        · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, reduceCtorEq, false_implies, implies_true]
        · simp only [↓reduceIte]
          step as ⟨ diff, hdiff ⟩
          split
          · simp only [WP.spec_ok]
            intro n hn
            injection hn with h0
            subst h0
            exact ⟨by scalar_tac, by intro h; exact Bool.noConfusion h⟩
          · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
      · rename_i hne48
        have hpos : (0#usize).val > 0 ∨ (start.val < «end».val ∧ raw.val[start.val]! ≠ 48#u8) := by
          right
          refine ⟨by scalar_tac, ?_⟩
          have hb0_eq : b0 = raw.val[start.val]! := by
            rw [hb0, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt_raw, Option.getD_some]
          rw [← hb0_eq]
          exact hne48
        apply WP.spec_mono (parse_bounded_decimal_loop_spec raw «end» max_value 0#usize start
          (by scalar_tac) (by scalar_tac) (by scalar_tac) hpos)
        intro o ho n hn
        have ⟨h1, h2⟩ := ho n hn
        exact ⟨h2, fun _ => h1⟩

/-- `parse_shard_count` は空スライスで既定値 `DEFAULT_MUTATION_SHARDS`（`4`）を返す。 -/
theorem parse_shard_count_empty (raw : Slice Std.U8) (hempty : raw.val = []) :
    mutate_model.shard.decide.parse_shard_count raw ⦃ o => o = some 4#usize ⦄ := by
  unfold mutate_model.shard.decide.parse_shard_count
  step as ⟨ b, hb ⟩
  have hbt : b = true := by
    apply hb.mpr
    simp only [Slice.length, hempty, List.length_nil]
  rw [hbt]
  simp only [↓reduceIte, WP.spec_ok, mutate_model.shard.decide.DEFAULT_MUTATION_SHARDS]

/-- `parse_shard_count_empty` の前提が空バイト列で非空に充足する例。 -/
example : ∃ raw : Slice Std.U8, raw.val = [] :=
  ⟨Array.to_slice (Array.make 0#usize []), rfl⟩

/-- `parse_shard_count` はどの入力でも panic せず、受理したシャード数は必ず `1 ≤ n ≤ 16` に収まる。 -/
theorem parse_shard_count_bounds (raw : Slice Std.U8) :
    mutate_model.shard.decide.parse_shard_count raw ⦃ o => ∀ n, o = some n → 1 ≤ n.val ∧ n.val ≤ 16 ⦄ := by
  unfold mutate_model.shard.decide.parse_shard_count
  step as ⟨ b, hb ⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨ o, ho ⟩
    rename_i n hn
    have ⟨hle, hge⟩ := ho n hn
    exact ⟨hge, by simp only [mutate_model.shard.decide.MAX_MUTATION_SHARDS] at hle; scalar_tac⟩
  · simp only [↓reduceIte, WP.spec_ok]
    intro n hn
    injection hn with hd
    subst hd
    simp only [mutate_model.shard.decide.DEFAULT_MUTATION_SHARDS]
    scalar_tac

@[step]
private theorem effective_shard_count_spec (item_count requested_shards : Std.Usize) :
    mutate_model.shard.decide.effective_shard_count item_count requested_shards ⦃ s =>
      s.val = if item_count.val = 0 ∨ requested_shards.val = 0 then 0
              else min item_count.val (min requested_shards.val 16) ⦄ := by
  unfold mutate_model.shard.decide.effective_shard_count
  simp only [mutate_model.shard.decide.MAX_MUTATION_SHARDS]
  split
  · rename_i h0; subst h0; simp only [WP.spec_ok]; scalar_tac
  · rename_i hne_item
    have hi_ne : item_count.val ≠ 0 := fun h => hne_item (UScalar.eq_of_val_eq h)
    split
    · rename_i h0; subst h0; simp only [WP.spec_ok]; scalar_tac
    · rename_i hne_req
      have hr_ne : requested_shards.val ≠ 0 := fun h => hne_req (UScalar.eq_of_val_eq h)
      have hne_or : ¬ (item_count.val = 0 ∨ requested_shards.val = 0) := by omega
      split
      · simp only [bind_ok]
        split <;> (simp only [WP.spec_ok]; scalar_tac)
      · simp only [bind_ok]
        split <;> (simp only [WP.spec_ok]; scalar_tac)

@[step]
private theorem saturating_add_u64_spec (left right : Std.U64) :
    mutate_model.shard.decide.saturating_add_u64 left right ⦃ _ => True ⦄ := by
  unfold mutate_model.shard.decide.saturating_add_u64
  have hmax_eq : core.num.U64.MAX.val = Std.U64.max := by
    simp [core.num.U64.MAX, Std.U64.rMax, Std.U64.max]
    scalar_tac
  have hmax : right.val ≤ core.num.U64.MAX.val := by rw [hmax_eq]; scalar_tac
  step as ⟨ i, hi ⟩
  split
  · rename_i hle
    have hsum : left.val + right.val ≤ Std.U64.max := by
      have hi' : i.val = Std.U64.max - right.val := by
        have hrmax : Std.U64.rMax = Std.U64.max := by simpa [core.num.U64.MAX] using hmax_eq
        simpa only [hrmax] using hi
      scalar_tac
    step as ⟨ _, _ ⟩
  · simp only [WP.spec_ok]

@[step]
private theorem pick_lightest_shard_spec (loads : Array Std.U64 16#usize) (shard_count : Std.Usize)
    (hpos : 0 < shard_count.val) (hle : shard_count.val ≤ 16) :
    mutate_model.shard.decide.pick_lightest_shard loads shard_count ⦃ s => s.val < shard_count.val ⦄ := by
  unfold mutate_model.shard.decide.pick_lightest_shard mutate_model.shard.decide.pick_lightest_shard_loop
  step as ⟨ best_load, _ ⟩
  apply loop.spec_decr_nat
    (fun (p : Std.Usize × Std.U64 × Std.Usize) => shard_count.val - p.2.2.val)
    (fun (p : Std.Usize × Std.U64 × Std.Usize) => p.1.val < shard_count.val ∧ p.2.2.val ≤ shard_count.val)
  · rintro ⟨bs, bl, sh⟩ ⟨hbs, hsh⟩
    unfold mutate_model.shard.decide.pick_lightest_shard_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ load, _ ⟩
      split
      · simp only [bind_ok]
        step as ⟨ sh1, _ ⟩
        exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
      · simp only [bind_ok]
        step as ⟨ sh1, _ ⟩
        exact ⟨hbs, by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
      exact hbs
  · exact ⟨by scalar_tac, by scalar_tac⟩

@[step]
private theorem add_shard_load_spec (loads : Array Std.U64 16#usize) (shard : Std.Usize) (delta : Std.U64)
    (hshard : shard.val < 16) :
    mutate_model.shard.decide.add_shard_load loads shard delta ⦃ _ => True ⦄ := by
  unfold mutate_model.shard.decide.add_shard_load
  step*

@[step]
private theorem next_lpt_item_spec (weights : Slice Std.U64) (has_prev : Bool)
    (prev_weight : Std.U64) (prev_index : Std.Usize) :
    mutate_model.shard.decide.next_lpt_item weights has_prev prev_weight prev_index ⦃ o =>
      ∀ idx, o = some idx → idx.val < weights.length ⦄ := by
  unfold mutate_model.shard.decide.next_lpt_item mutate_model.shard.decide.next_lpt_item_loop
  have hloop :
      loop
        (fun (best_index1, best_weight1, j1) =>
          mutate_model.shard.decide.next_lpt_item_loop.body weights has_prev
            prev_weight prev_index (Slice.len weights) best_index1 best_weight1 j1)
        (Slice.len weights, 0#u64, 0#usize) ⦃ _ => True ⦄ := by
    apply loop.spec_decr_nat
      (fun (p : Std.Usize × Std.U64 × Std.Usize) => weights.length - p.2.2.val)
      (fun (p : Std.Usize × Std.U64 × Std.Usize) => p.2.2.val ≤ weights.length)
    · rintro ⟨bi, bw, j⟩ hj
      unfold mutate_model.shard.decide.next_lpt_item_loop.body
      dsimp only
      split
      · rename_i hlt
        step as ⟨ w, _ ⟩
        have h_ap :
            (if has_prev = true then
              if w < prev_weight then ok true
              else if w = prev_weight then ok (decide (j > prev_index))
              else ok false
            else ok true) ⦃ _ => True ⦄ := by
          cases has_prev
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          · simp only [↓reduceIte]
            split
            · simp only [WP.spec_ok]
            · split <;> simp only [WP.spec_ok]
        step as ⟨ ap ⟩
        have h_pair :
            (if ap = true then
              if bi = Slice.len weights then ok (j, w)
              else if w > bw then ok (j, w)
              else ok (bi, bw)
            else ok (bi, bw)) ⦃ _ => True ⦄ := by
          cases ap
          · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
          · simp only [↓reduceIte]
            split
            · simp only [WP.spec_ok]
            · split <;> simp only [WP.spec_ok]
        step as ⟨ next_pair ⟩
        step as ⟨ j1, _ ⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
      · simp only [WP.spec_ok]
    · scalar_tac
  dsimp only
  step as ⟨ best_index ⟩
  split
  · rename_i hlt
    simp only [WP.spec_ok]
    intro idx hidx
    injection hidx with hbi
    subst hbi
    scalar_tac
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]

@[step]
private theorem shard_for_item_loop_spec
    (weights : Slice Std.U64) (shard_count target_item : Std.Usize)
    (loads : Array Std.U64 16#usize)
    (hpos : 0 < shard_count.val) (hle : shard_count.val ≤ 16) :
    mutate_model.shard.decide.shard_for_item_loop weights shard_count target_item loads ⦃ s =>
      s.val < shard_count.val ⦄ := by
  unfold mutate_model.shard.decide.shard_for_item_loop mutate_model.shard.decide.shard_for_item_loop_loop
  apply loop.spec_decr_nat
    (fun (p : Array Std.U64 16#usize × Std.U64 × Std.Usize × Std.Usize) => weights.length - p.2.2.2.val)
    (fun (p : Array Std.U64 16#usize × Std.U64 × Std.Usize × Std.Usize) => p.2.2.2.val ≤ weights.length)
  · rintro ⟨ls, pw, pi, st⟩ hst
    unfold mutate_model.shard.decide.shard_for_item_loop_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ o, ho ⟩
      cases o with
      | none =>
        simp only [WP.spec_ok]
        scalar_tac
      | some best_index =>
        have hbi_lt : best_index.val < weights.length := ho best_index rfl
        step as ⟨ best_shard, hbs ⟩
        split
        · simp only [WP.spec_ok]
          exact hbs
        · step as ⟨ bw, _ ⟩
          have hbs16 : best_shard.val < 16 := by scalar_tac
          step as ⟨ ls1 ⟩
          step as ⟨ st1, _ ⟩
          exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
      scalar_tac
  · scalar_tac

/-- 全定義被覆: `item_count > 0` かつ `requested_shards > 0` のとき、すべての定義 `item < weights.length` は
正当なシャード `s < min weights.length (min requested_shards 16)` へ必ず割り当てられる。 -/
@[step]
theorem shard_for_item_covers_all
    (weights : Slice Std.U64) (requested_shards item : Std.Usize)
    (hreq : 0 < requested_shards.val) (hitem : item.val < weights.length) :
    mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ o =>
      ∃ s, o = some s ∧ s.val < min weights.length (min requested_shards.val 16) ⦄ := by
  unfold mutate_model.shard.decide.shard_for_item
  dsimp only
  step as ⟨ sc, hsc ⟩
  have hsc_eq : sc.val = min weights.length (min requested_shards.val 16) := by
    split at hsc
    · scalar_tac
    · simpa only [Slice.len_val] using hsc
  have hsc_pos : 0 < sc.val := by scalar_tac
  have hsc_le16 : sc.val ≤ 16 := by scalar_tac
  have hsc_ne0 : ¬ (sc = 0#usize) := by
    intro h0
    subst h0
    scalar_tac
  simp only [hsc_ne0, ↓reduceIte]
  have hnot_ge : ¬ (item ≥ Slice.len weights) := by scalar_tac
  simp only [hnot_ge, ↓reduceIte]
  step as ⟨ assigned, hassigned ⟩
  exact ⟨assigned, rfl, by scalar_tac⟩

/-- `shard_for_item_covers_all` の前提が非空に充足する例。 -/
example : ∃ (weights : Slice Std.U64) (requested_shards item : Std.Usize),
    0 < requested_shards.val ∧ item.val < weights.length :=
  ⟨Array.to_slice (Array.make 1#usize [130#u64]), 4#usize, 0#usize, by decide, by decide⟩

@[step]
private theorem shard_for_item_no_panic (weights : Slice Std.U64) (requested_shards item : Std.Usize) :
    mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ _ => True ⦄ := by
  unfold mutate_model.shard.decide.shard_for_item
  dsimp only
  step as ⟨ sc, hsc ⟩
  split
  · simp only [WP.spec_ok]
  · rename_i hsc_ne0
    split
    · simp only [WP.spec_ok]
    · have hsc_pos : 0 < sc.val := by
        by_contra h0
        apply hsc_ne0
        apply UScalar.eq_of_val_eq
        scalar_tac
      have hsc_le16 : sc.val ≤ 16 := by
        split at hsc <;> omega
      step as ⟨ _ ⟩

@[step]
private theorem item_in_shard_no_panic (weights : Slice Std.U64) (requested_shards item shard : Std.Usize) :
    mutate_model.shard.decide.item_in_shard weights requested_shards item shard ⦃ _ => True ⦄ := by
  unfold mutate_model.shard.decide.item_in_shard
  step as ⟨ o ⟩
  cases o <;> simp only [WP.spec_ok]

/-- 重複ゼロ（一意帰属）: 任意の定義 `item` がシャード `s1` と `s2` の両方に属するなら、必ず `s1 = s2` である。 -/
theorem item_in_shard_unique
    (weights : Slice Std.U64) (requested_shards item s1 s2 : Std.Usize) :
    mutate_model.shard.decide.item_in_shard weights requested_shards item s1 ⦃ b1 =>
      mutate_model.shard.decide.item_in_shard weights requested_shards item s2 ⦃ b2 =>
        b1 = true → b2 = true → s1 = s2 ⦄ ⦄ := by
  rcases spec_exists_ok (shard_for_item_no_panic weights requested_shards item) with ⟨o, ho, _⟩
  unfold mutate_model.shard.decide.item_in_shard
  rw [ho]
  cases o with
  | none =>
    simp only [bind_ok, WP.spec_ok, Bool.false_eq_true, false_implies, implies_true]
  | some assigned =>
    simp only [bind_ok, WP.spec_ok, decide_eq_true_eq]
    intro h1 h2
    exact h1.symm.trans h2

/-- 決定性: 同一入力に対する `shard_for_item` は常に同一のシャード割当を返す。 -/
theorem shard_for_item_deterministic
    (weights : Slice Std.U64) (requested_shards item : Std.Usize) :
    mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ r1 =>
      mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ r2 => r1 = r2 ⦄ ⦄ := by
  rcases spec_exists_ok (shard_for_item_no_panic weights requested_shards item) with ⟨o, ho, _⟩
  rw [ho]
  simp only [WP.spec_ok]

/-- 順序不変: `next_item_in_shard` はどの入力でも panic せず、項目 `idx` を返すときは必ず
`from ≤ idx < weights.length` かつ `idx` が指定シャードに属する。これにより `from := idx + 1` と進める走査は
元のソート順（厳密単調増加）を保つ。 -/
theorem next_item_in_shard_ordered
    (weights : Slice Std.U64) (requested_shards shard «from» : Std.Usize) :
    mutate_model.shard.decide.next_item_in_shard weights requested_shards shard «from» ⦃ o =>
      ∀ idx, o = some idx →
        «from».val ≤ idx.val ∧ idx.val < weights.length ∧
        mutate_model.shard.decide.item_in_shard weights requested_shards idx shard = ok true ⦄ := by
  unfold mutate_model.shard.decide.next_item_in_shard mutate_model.shard.decide.next_item_in_shard_loop
  apply loop.spec_decr_nat
    (fun (i : Std.Usize) => weights.length - i.val)
    (fun (i : Std.Usize) => «from».val ≤ i.val)
  · intro i hi
    unfold mutate_model.shard.decide.next_item_in_shard_loop.body
    dsimp only
    split
    · rename_i hlt
      rcases spec_exists_ok (item_in_shard_no_panic weights requested_shards i shard) with ⟨b, hb, _⟩
      rw [hb]
      simp only [bind_ok]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨ i1, _ ⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
      · simp only [↓reduceIte, WP.spec_ok]
        intro idx hidx
        injection hidx with hi_eq
        subst hi_eq
        exact ⟨hi, by scalar_tac, hb⟩
    · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
  · exact Nat.le_refl _

/-- 非スキップ性: `next_item_in_shard` は `from` 以降で指定シャードに属する定義を飛ばさない。
`some idx` を返すなら `from ≤ k < idx` を満たすすべての `k` で `item_in_shard` が `ok false` であり、
`none` を返すなら `from ≤ k < weights.length` を満たすすべての `k` で `item_in_shard` が `ok false` である。 -/
theorem next_item_in_shard_no_skip
    (weights : Slice Std.U64) (requested_shards shard «from» : Std.Usize) :
    mutate_model.shard.decide.next_item_in_shard weights requested_shards shard «from» ⦃ o =>
      (∀ idx, o = some idx →
        ∀ k : Std.Usize, «from».val ≤ k.val → k.val < idx.val →
          mutate_model.shard.decide.item_in_shard weights requested_shards k shard = ok false) ∧
      (o = none →
        ∀ k : Std.Usize, «from».val ≤ k.val → k.val < weights.length →
          mutate_model.shard.decide.item_in_shard weights requested_shards k shard = ok false) ⦄ := by
  unfold mutate_model.shard.decide.next_item_in_shard mutate_model.shard.decide.next_item_in_shard_loop
  apply loop.spec_decr_nat
    (fun (i : Std.Usize) => weights.length - i.val)
    (fun (i : Std.Usize) =>
      «from».val ≤ i.val ∧
      ∀ k : Std.Usize, «from».val ≤ k.val → k.val < i.val →
        mutate_model.shard.decide.item_in_shard weights requested_shards k shard = ok false)
  · rintro i ⟨hi, hskip⟩
    unfold mutate_model.shard.decide.next_item_in_shard_loop.body
    dsimp only
    split
    · rename_i hlt
      rcases spec_exists_ok (item_in_shard_no_panic weights requested_shards i shard) with ⟨b, hb, _⟩
      rw [hb]
      simp only [bind_ok]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        step as ⟨ i1, hi1 ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro k hfk hki1
        by_cases hki : k.val < i.val
        · exact hskip k hfk hki
        · have hkeq : k = i := UScalar.eq_of_val_eq (by scalar_tac)
          subst hkeq
          exact hb
      · simp only [↓reduceIte, WP.spec_ok]
        refine ⟨?_, by intro h; cases h⟩
        intro idx hidx k hfk hki
        injection hidx with hi_eq
        subst hi_eq
        exact hskip k hfk hki
    · rename_i hge
      simp only [WP.spec_ok]
      refine ⟨(by intro idx hidx; cases hidx), ?_⟩
      intro _ k hfk hklen
      exact hskip k hfk (by scalar_tac)
  · refine ⟨Nat.le_refl _, ?_⟩
    intro k hfk hlt
    scalar_tac

private theorem ok_eq_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have hs : (ok a : Result α) ⦃ x => x = a ⦄ := (WP.spec_ok a).mpr rfl
  rw [h] at hs
  exact ((WP.spec_ok b).mp hs).symm

private theorem shard_for_item_zero_none
    (weights : Slice Std.U64) (requested_shards item : Std.Usize)
    (hzero : weights.length = 0 ∨ requested_shards.val = 0) :
    mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ o => o = none ⦄ := by
  unfold mutate_model.shard.decide.shard_for_item
  dsimp only
  step as ⟨ sc, hsc ⟩
  have hsc0 : sc = 0#usize := by
    apply UScalar.eq_of_val_eq
    have hcond : (Slice.len weights).val = 0 ∨ requested_shards.val = 0 := by
      simpa only [Slice.len_val] using hzero
    simp only [hcond, ↓reduceIte] at hsc
    exact hsc
  simp only [hsc0, ↓reduceIte, WP.spec_ok]

private theorem item_in_shard_zero_false
    (weights : Slice Std.U64) (requested_shards item shard : Std.Usize)
    (hzero : weights.length = 0 ∨ requested_shards.val = 0) :
    mutate_model.shard.decide.item_in_shard weights requested_shards item shard = ok false := by
  rcases spec_exists_ok (shard_for_item_zero_none weights requested_shards item hzero) with ⟨o, ho, hnone⟩
  subst hnone
  unfold mutate_model.shard.decide.item_in_shard
  rw [ho]
  simp only [bind_ok]

/-- 動的シャード分割と元のソート順列挙の整合性:
- 定義数または指定シャード数が `0` のとき、有効シャード数は `0` であり、任意の定義の割当も `next_item_in_shard` の結果も `none` となる。
- どちらも正のとき、有効シャード数は `min weights.length (min requested_shards 16)` に一致し、
  任意の定義 `item < weights.length` は `0..eff` の範囲へ必ず割り当てられ、
  `next_item_in_shard` は `from ≤ idx < weights.length` かつ指定シャード所属の最小添字を飛ばさずに返す
  （`some idx` なら `from ≤ k < idx` はすべて非所属、`none` なら `from ≤ k < weights.length` はすべて非所属）。

Quint との違い: Quint モデルは小標本（`SHARD_WEIGHT_SAMPLES`・`SHARD_REQUESTED_SAMPLES`、要素数最大 3・要求最大 4）
に対する参照表 `SHARD_LPT_TABLE` 上で不変条件を検査するのに対し、Lean では任意の重み列・任意の要求数（上限 `16` の
丸めを含む）・任意のシャード番号・任意の走査開始位置に対する普遍性質として証明する。

Quint: models/tooling/mutate_model_shard.qnt :: shardPartitionAndOrderValid -/
theorem shardPartitionAndOrderValid
    (weights : Slice Std.U64) (requested_shards item shard «from» : Std.Usize) :
    mutate_model.shard.decide.effective_shard_count (Slice.len weights) requested_shards ⦃ eff =>
      if weights.length = 0 ∨ requested_shards.val = 0 then
        eff.val = 0 ∧
        mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ o => o = none ⦄ ∧
        mutate_model.shard.decide.next_item_in_shard weights requested_shards shard «from» ⦃ o => o = none ⦄
      else
        eff.val = min weights.length (min requested_shards.val 16) ∧
        (item.val < weights.length →
          mutate_model.shard.decide.shard_for_item weights requested_shards item ⦃ o =>
            ∃ s, o = some s ∧ s.val < eff.val ⦄) ∧
        mutate_model.shard.decide.next_item_in_shard weights requested_shards shard «from» ⦃ o =>
          (∀ idx, o = some idx →
            «from».val ≤ idx.val ∧ idx.val < weights.length ∧
            mutate_model.shard.decide.item_in_shard weights requested_shards idx shard = ok true ∧
            ∀ k : Std.Usize, «from».val ≤ k.val → k.val < idx.val →
              mutate_model.shard.decide.item_in_shard weights requested_shards k shard = ok false) ∧
          (o = none →
            ∀ k : Std.Usize, «from».val ≤ k.val → k.val < weights.length →
              mutate_model.shard.decide.item_in_shard weights requested_shards k shard = ok false) ⦄ ⦄ := by
  apply WP.spec_mono (effective_shard_count_spec (Slice.len weights) requested_shards)
  intro eff heff
  have heff' : eff.val = if weights.length = 0 ∨ requested_shards.val = 0 then 0
      else min weights.length (min requested_shards.val 16) := by
    simpa only [Slice.len_val] using heff
  by_cases hzero : weights.length = 0 ∨ requested_shards.val = 0
  · simp only [hzero, ↓reduceIte] at heff' ⊢
    refine ⟨heff', shard_for_item_zero_none weights requested_shards item hzero, ?_⟩
    apply WP.spec_mono (next_item_in_shard_ordered weights requested_shards shard «from»)
    intro o ho
    cases o with
    | none => rfl
    | some idx =>
      have htrue := (ho idx rfl).2.2
      have hfalse := item_in_shard_zero_false weights requested_shards idx shard hzero
      rw [hfalse] at htrue
      exact Bool.noConfusion (ok_eq_inj htrue)
  · simp only [hzero, ↓reduceIte] at heff' ⊢
    have hreq : 0 < requested_shards.val := by
      have hne : requested_shards.val ≠ 0 := fun h => hzero (Or.inr h)
      scalar_tac
    refine ⟨heff', ?_, ?_⟩
    · intro hitem
      apply WP.spec_mono (shard_for_item_covers_all weights requested_shards item hreq hitem)
      intro o ho
      rcases ho with ⟨s, hs, hslt⟩
      exact ⟨s, hs, by rw [heff']; exact hslt⟩
    · rcases spec_exists_ok (next_item_in_shard_ordered weights requested_shards shard «from») with
        ⟨o, ho, hord⟩
      rcases spec_exists_ok (next_item_in_shard_no_skip weights requested_shards shard «from») with
        ⟨o', ho', hns_some, hns_none⟩
      rw [ho] at ho'
      have hoo := ok_eq_inj ho'
      subst hoo
      rw [ho]
      simp only [WP.spec_ok]
      refine ⟨?_, hns_none⟩
      intro idx hidx
      have ⟨hge, hlt, hin⟩ := hord idx hidx
      exact ⟨hge, hlt, hin, hns_some idx hidx⟩

/-- `shardPartitionAndOrderValid` の非空枝（`weights.length > 0 ∧ requested_shards > 0 ∧ item < weights.length`）が
具体的な入力で充足する例。 -/
example : ∃ (weights : Slice Std.U64) (requested_shards item : Std.Usize),
    ¬ (weights.length = 0 ∨ requested_shards.val = 0) ∧ item.val < weights.length := by
  refine ⟨Array.to_slice (Array.make 3#usize [3#u64, 7#u64, 7#u64]), 2#usize, 0#usize, ?_, ?_⟩
  · decide
  · decide

private theorem workflow_equal_loop_spec (left right : Slice Std.U8) (index : Std.Usize)
    (hlen : left.length = right.length) (hi : index.val ≤ left.length)
    (hpre : left.val.take index.val = right.val.take index.val) :
    workflow.bytes.equal_loop left right index ⦃ b => b = true ↔ left.val = right.val ⦄ := by
  unfold workflow.bytes.equal_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => left.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ left.length ∧ left.val.take i.val = right.val.take i.val)
  · rintro i ⟨hi', hpre'⟩
    unfold workflow.bytes.equal_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      split
      · rename_i hxy
        simp only [WP.spec_ok, reduceCtorEq, false_iff]
        intro hlr
        have heq : x = y := by simp only [hx, hy, hlr]
        simp [heq] at hxy
      · rename_i hxy
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hxy
        step as ⟨ i1, hi1 ⟩
        have hi1_val : i1.val = i.val + 1 := by scalar_tac
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hi1_val, take_succ_of_lt _ _ (by scalar_tac), take_succ_of_lt _ _ (by scalar_tac), hpre']
        have heq : left.val[i.val]'(by scalar_tac) = right.val[i.val]'(by scalar_tac) := by
          rw [← hx, ← hy, hxy]
        rw [heq]
    · rename_i hge
      simp only [WP.spec_ok, true_iff]
      have hge_eq : i.val = left.length := by scalar_tac
      have h1 : left.val.take i.val = left.val := List.take_of_length_le (by rw [hge_eq])
      have h2 : right.val.take i.val = right.val := List.take_of_length_le (by rw [hge_eq, hlen])
      rw [← h1, ← h2, hpre']
  · exact ⟨hi, hpre⟩

@[step]
private theorem workflow_equal_spec (left right : Slice Std.U8) :
    workflow.bytes.equal left right ⦃ b => b = true ↔ left.val = right.val ⦄ := by
  unfold workflow.bytes.equal
  dsimp only
  split
  · rename_i hne
    simp only [WP.spec_ok, reduceCtorEq, false_iff]
    intro h
    simp only [bne_iff_ne, ne_eq] at hne
    apply hne
    apply UScalar.eq_of_val_eq
    simp only [Slice.len_val, Slice.length, h]
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq
    have hlen : left.length = right.length := by
      have := congrArg UScalar.val heq
      simpa only [Slice.len_val] using this
    exact workflow_equal_loop_spec left right 0#usize hlen (Nat.zero_le _) rfl

/-- `success` の 7 バイト（ASCII）。Rust の定数を参照せずに直接書く。 -/
def GateSuccessBytes : List Std.U8 :=
  [115#u8, 117#u8, 99#u8, 99#u8, 101#u8, 115#u8, 115#u8]

/-- Anti-skip 健全性: `mutate_model_gate_passes` が `true` を返すのは、計画結果がちょうど `"success"`、
シャード数が正（`shard_count > 0`）、かつ全シャード結果がちょうど `"success"` のとき、またそのときに限る。
計画失敗・空展開（`shard_count = 0`）・シャードの `skipped`/`failure`/`cancelled`/空はいずれも必ず拒否（`false`）する。

Quint との違い: Quint モデルは有限標本集合（`SHARD_GATE_RESULTS` と `SHARD_GATE_COUNTS = {0, 2}`）上で
不変条件を検査するのに対し、Lean では任意のバイト列と任意の `usize` に対して双方向同値（`↔`）を証明する。
`shard_count` の上限 `16`（`1..=16`）は `parse_shard_count_bounds` および `effective_shard_count` 側で保証され、
本関数はゲート入口で `0 < shard_count` を検査する。

Quint: models/tooling/mutate_model_shard.qnt :: shardGateAntiSkip -/
theorem shardGateAntiSkip
    (plan_result : Slice Std.U8) (shard_count : Std.Usize) (shards_result : Slice Std.U8) :
    mutate_model.shard.decide.mutate_model_gate_passes plan_result shard_count shards_result ⦃ b =>
      b = true ↔ plan_result.val = GateSuccessBytes ∧ 0 < shard_count.val ∧ shards_result.val = GateSuccessBytes ⦄ := by
  have hsucc : workflow.required.SUCCESS.val = GateSuccessBytes := by
    unfold workflow.required.SUCCESS GateSuccessBytes
    rfl
  unfold mutate_model.shard.decide.mutate_model_gate_passes workflow.required.succeeded
  step as ⟨ bp, hbp ⟩
  rw [hsucc] at hbp
  cases bp
  · simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok, false_iff, not_and]
    intro hp
    exact Bool.noConfusion (hbp.mpr hp)
  · simp only [↓reduceIte]
    split
    · rename_i hpos
      step as ⟨ bs, hbs ⟩
      rw [hsucc] at hbs
      constructor
      · intro hs
        exact ⟨hbp.mp rfl, by scalar_tac, hbs.mp hs⟩
      · rintro ⟨_, _, hs⟩
        exact hbs.mpr hs
    · rename_i hnpos
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff, not_and]
      intro _ hpos _
      exact hnpos (by scalar_tac)

/-- `shardGateAntiSkip` の通過条件（計画成功・`1 ≤ shard_count ≤ 16`・全シャード成功）が具体的な入力で充足する例。 -/
example : ∃ (plan_result : Slice Std.U8) (shard_count : Std.Usize) (shards_result : Slice Std.U8),
    plan_result.val = GateSuccessBytes ∧ 1 ≤ shard_count.val ∧ shard_count.val ≤ 16 ∧
    shards_result.val = GateSuccessBytes :=
  ⟨Array.to_slice (Array.make 7#usize [115#u8, 117#u8, 99#u8, 99#u8, 101#u8, 115#u8, 115#u8]), 4#usize,
    Array.to_slice (Array.make 7#usize [115#u8, 117#u8, 99#u8, 99#u8, 101#u8, 115#u8, 115#u8]),
    rfl, by decide, by decide, rfl⟩

/-- `shardGateAntiSkip` の既存補助定理名。 -/
theorem mutate_model_gate_anti_skip
    (plan_result : Slice Std.U8) (shard_count : Std.Usize) (shards_result : Slice Std.U8) :
    mutate_model.shard.decide.mutate_model_gate_passes plan_result shard_count shards_result ⦃ b =>
      b = true ↔ plan_result.val = GateSuccessBytes ∧ 0 < shard_count.val ∧ shards_result.val = GateSuccessBytes ⦄ :=
  shardGateAntiSkip plan_result shard_count shards_result

/-- `ShardSpec::parse` は `raw.length < Usize.max` の任意の入力で panic せず、受理した `<index>/<total>` は必ず
`index < total ∧ 1 ≤ total ≤ 16` を満たす。 -/
theorem shard_spec_parse_bounds (raw : Slice Std.U8) (hraw : raw.length < Std.Usize.max) :
    mutate_model.shard.shard_spec.ShardSpec.parse raw ⦃ o =>
      ∀ spec, o = some spec → spec.index.val < spec.total.val ∧ 1 ≤ spec.total.val ∧ spec.total.val ≤ 16 ⦄ := by
  unfold mutate_model.shard.shard_spec.ShardSpec.parse mutate_model.shard.shard_spec.ShardSpec.parse_loop
  have hloop :
      loop
        (fun slash1 => mutate_model.shard.shard_spec.ShardSpec.parse_loop.body raw slash1)
        0#usize ⦃ slash => slash.val ≤ raw.length ⦄ := by
    apply loop.spec_decr_nat (fun (s : Std.Usize) => raw.length - s.val)
      (fun (s : Std.Usize) => s.val ≤ raw.length)
    · intro s hs
      unfold mutate_model.shard.shard_spec.ShardSpec.parse_loop.body
      dsimp only
      split
      · rename_i hlt
        step as ⟨ ch, _ ⟩
        split
        · step as ⟨ s1, _ ⟩
          exact ⟨by scalar_tac, by scalar_tac⟩
        · simp only [WP.spec_ok]
          exact hs
      · simp only [WP.spec_ok]
        exact hs
    · exact Nat.zero_le _
  step as ⟨ slash, hslash ⟩
  split
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
  · step as ⟨ slash1, hslash1 ⟩
    split
    · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
    · step as ⟨ o_idx, ho_idx ⟩
      cases o_idx with
      | none => simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
      | some idx =>
        step as ⟨ o_tot, ho_tot ⟩
        cases o_tot with
        | none => simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true]
        | some tot =>
          have ⟨htot_le, htot_ge⟩ := ho_tot tot rfl
          by_cases hge : idx ≥ tot
          · simp only [hge, ↓reduceIte, WP.spec_ok, reduceCtorEq, false_implies, implies_true]
          · simp only [hge, ↓reduceIte, WP.spec_ok]
            intro spec hspec
            injection hspec with heq
            subst heq
            simp only [mutate_model.shard.decide.MAX_MUTATION_SHARDS] at htot_le
            exact ⟨by scalar_tac, htot_ge, by scalar_tac⟩

/-- `shard_spec_parse_bounds` の前提が有効な入力 `"0/1"` で非空に充足し、受理境界を満たす例。 -/
example : ∃ raw : Slice Std.U8, raw.length < Std.Usize.max ∧ raw.val = [48#u8, 47#u8, 49#u8] := by
  refine ⟨Array.to_slice (Array.make 3#usize [48#u8, 47#u8, 49#u8]), ?_, rfl⟩
  have hlen : (Array.to_slice (Array.make 3#usize [48#u8, 47#u8, 49#u8])).length = 3 := rfl
  rw [hlen]
  scalar_tac

end fraktory_tool_decision.MutateModel
