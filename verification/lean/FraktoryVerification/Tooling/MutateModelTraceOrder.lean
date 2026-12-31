import FraktoryVerification.Generated.FraktoryToolDecision

/-!
# `crates/fraktory-tool-decision/src/mutate_model/trace_order` の証明

翻訳元 Quint モデル: `models/tooling/mutate_model_trace_order.qnt`

## Quint 不変条件と公開定理の対応表

| Quint 不変条件（`models/tooling/mutate_model_trace_order.qnt`） | Lean 公開定理 |
| --- | --- |
| `uniqueIffAllConditionsHold` | `uniqueIffAllConditionsHold` |
| `verdictIsUniqueMatchesFlag` | `verdictIsUniqueMatchesFlag` |
| `unmutatedFailedRejects` | `unmutatedFailedRejects` |
| `unreadableOrDiffersNeverUnique` | `unreadableOrDiffersNeverUnique` |
| `verdictListUniqueIffEveryTraceValid` | `verdictListUniqueIffEveryTraceValid` |

## Quint モデルと Lean 定理の差分表

| 観点 | Quint モデル（`mutate_model_trace_order.qnt`） | Lean 証明（`MutateModelTraceOrder.lean`） |
| --- | --- | --- |
| 整数の範囲 | 有限標本（`PART_SAMPLES = {0, 1}`、`TOTAL_SAMPLES = {0..4}`） | 全 `Std.U32` 値域（`0..=u32::MAX`）、`u64` 合算および `verdicts.len() > u32::MAX` 範囲外拒否の非 panic を含む |
| 判定結果の表現 | 文字列（`"Unique"` など） | 代数的データ型 `TraceOrderVerdict` / `MbtVerdict` |
| 入力構造 | 個別状態変数および有限列標本 `VERDICT_LIST_SAMPLES` | `TraceOrderInput` 構造体および任意長スライス `Slice MbtVerdict` |
-/

namespace fraktory_tool_decision.MutateModelTraceOrder

open Aeneas Aeneas.Std WP
open mutate_model.mbt_verdict
open mutate_model.trace_order.trace_order_input
open mutate_model.trace_order.trace_order_verdict
open mutate_model.trace_order.decide

/-- `TraceOrderInput.new` は引数をそのままフィールドに格納し、常に panic せずに成功する。 -/
@[local step]
private theorem trace_order_input_new_spec
    (unmutated_ok : Bool) (total_traces passed matched differs unreadable : Std.U32) :
    TraceOrderInput.new unmutated_ok total_traces passed matched differs unreadable ⦃ inp =>
      inp = { unmutated_ok, total_traces, passed, matched, differs, unreadable } ⦄ := by
  unfold TraceOrderInput.new
  simp

/-- 4 つの `U32` 値を `U64` へ昇格して加算する一連の演算は、任意の `U32` 入力でオーバーフローせず
    自然数の和をそのまま返す。 -/
@[local step]
private theorem u32_four_sum_u64_spec (a b c d : Std.U32) :
    (do
      let i ← lift (UScalar.cast .U64 a)
      let i1 ← lift (UScalar.cast .U64 b)
      let i2 ← i + i1
      let i3 ← lift (UScalar.cast .U64 c)
      let i4 ← i2 + i3
      let i5 ← lift (UScalar.cast .U64 d)
      i4 + i5) ⦃ sum =>
      sum.val = a.val + b.val + c.val + d.val ⦄ := by
  step*

/-- `decide` の判定仕様（補助補題）: 任意の `TraceOrderInput` で panic せず、
    `Unique` を返すことと 6 条件の論理積が同値である。 -/
@[local step]
private theorem decide_unique_iff_private (input : TraceOrderInput) :
    mutate_model.trace_order.decide.decide input ⦃ v =>
      v = TraceOrderVerdict.Unique ↔
        (input.unmutated_ok = true ∧
          0 < input.total_traces.val ∧
          input.passed.val + input.matched.val + input.differs.val + input.unreadable.val =
            input.total_traces.val ∧
          input.unreadable.val = 0 ∧
          input.differs.val = 0 ∧
          1 ≤ input.matched.val) ⦄ := by
  unfold mutate_model.trace_order.decide.decide
  cases huok : input.unmutated_ok
  · simp
  · simp only [↓reduceIte, true_and]
    by_cases htot : input.total_traces = 0#u32
    · rw [htot]
      simp
    · simp only [htot, ↓reduceIte]
      step*
      scalar_tac

/-- `aggregate_counts_loop` の不変条件（補助補題）: スライス長が `U32.max` 以下なら、
    ループは必ず停止し、4 分類の合計・`Matched` 存在・`Differs`/`Unreadable` 非存在を正確に集計する。 -/
@[local step]
private theorem aggregate_counts_loop_spec
    (verdicts : Slice MbtVerdict)
    (total_usize : Std.Usize)
    (passed matched differs unreadable : Std.U32)
    (index : Std.Usize)
    (hlen : total_usize.val = verdicts.length)
    (hbound : verdicts.length ≤ U32.max)
    (hidx : index.val ≤ verdicts.length)
    (hsum : passed.val + matched.val + differs.val + unreadable.val = index.val)
    (hmat : 1 ≤ matched.val ↔ ∃ j : Nat, j < index.val ∧ verdicts.val[j]? = some MbtVerdict.Matched)
    (hdif : differs.val = 0 ↔ ∀ j : Nat, j < index.val → verdicts.val[j]? ≠ some MbtVerdict.Differs)
    (hunr : unreadable.val = 0 ↔ ∀ j : Nat, j < index.val → verdicts.val[j]? ≠ some MbtVerdict.Unreadable) :
    aggregate_counts_loop verdicts total_usize passed matched differs unreadable index ⦃ res =>
      res.1.val + res.2.1.val + res.2.2.1.val + res.2.2.2.val = verdicts.length ∧
      (1 ≤ res.2.1.val ↔ ∃ j : Nat, j < verdicts.length ∧ verdicts.val[j]? = some MbtVerdict.Matched) ∧
      (res.2.2.1.val = 0 ↔ ∀ j : Nat, j < verdicts.length → verdicts.val[j]? ≠ some MbtVerdict.Differs) ∧
      (res.2.2.2.val = 0 ↔ ∀ j : Nat, j < verdicts.length → verdicts.val[j]? ≠ some MbtVerdict.Unreadable) ⦄ := by
  unfold aggregate_counts_loop
  apply loop.spec_decr_nat
    (measure := fun s : Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.Usize =>
      verdicts.length - s.2.2.2.2.val)
    (inv := fun s : Std.U32 × Std.U32 × Std.U32 × Std.U32 × Std.Usize =>
      s.2.2.2.2.val ≤ verdicts.length ∧
      s.1.val + s.2.1.val + s.2.2.1.val + s.2.2.2.1.val = s.2.2.2.2.val ∧
      (1 ≤ s.2.1.val ↔ ∃ j : Nat, j < s.2.2.2.2.val ∧ verdicts.val[j]? = some MbtVerdict.Matched) ∧
      (s.2.2.1.val = 0 ↔ ∀ j : Nat, j < s.2.2.2.2.val → verdicts.val[j]? ≠ some MbtVerdict.Differs) ∧
      (s.2.2.2.1.val = 0 ↔ ∀ j : Nat, j < s.2.2.2.2.val → verdicts.val[j]? ≠ some MbtVerdict.Unreadable))
  · rintro ⟨p, m, d, u, idx⟩ ⟨hidx', hsum', hmat', hdif', hunr'⟩
    unfold aggregate_counts_loop.body
    by_cases hlt : idx < total_usize
    · simp only [hlt, ↓reduceIte]
      have hidx_lt : idx.val < verdicts.length := by scalar_tac
      step as ⟨mv, hmv⟩
      have hmv_get : verdicts.val[idx.val]? = some mv := by
        rw [List.getElem?_eq_getElem hidx_lt]
        exact congrArg some hmv.symm
      cases hcase : mv
      · step*
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · scalar_tac
        · constructor
          · intro _
            exact ⟨idx.val, by scalar_tac, by rw [hmv_get, hcase]⟩
          · intro _
            scalar_tac
        · constructor
          · intro hd0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hdif'.mp hd0) j (by scalar_tac)
          · intro hall
            exact hdif'.mpr (fun j hj => hall j (by scalar_tac))
        · constructor
          · intro hu0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hunr'.mp hu0) j (by scalar_tac)
          · intro hall
            exact hunr'.mpr (fun j hj => hall j (by scalar_tac))
        · scalar_tac
      · step*
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · scalar_tac
        · constructor
          · intro hm1
            rcases hmat'.mp hm1 with ⟨j, hj, hjeq⟩
            exact ⟨j, by scalar_tac, hjeq⟩
          · rintro ⟨j, hj, hjeq⟩
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase] at hjeq
              cases hjeq
            · exact hmat'.mpr ⟨j, by scalar_tac, hjeq⟩
        · constructor
          · intro hd0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hdif'.mp hd0) j (by scalar_tac)
          · intro hall
            exact hdif'.mpr (fun j hj => hall j (by scalar_tac))
        · constructor
          · intro hu0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hunr'.mp hu0) j (by scalar_tac)
          · intro hall
            exact hunr'.mpr (fun j hj => hall j (by scalar_tac))
        · scalar_tac
      · step*
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · scalar_tac
        · constructor
          · intro hm1
            rcases hmat'.mp hm1 with ⟨j, hj, hjeq⟩
            exact ⟨j, by scalar_tac, hjeq⟩
          · rintro ⟨j, hj, hjeq⟩
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase] at hjeq
              cases hjeq
            · exact hmat'.mpr ⟨j, by scalar_tac, hjeq⟩
        · constructor
          · intro hd0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hdif'.mp hd0) j (by scalar_tac)
          · intro hall
            exact hdif'.mpr (fun j hj => hall j (by scalar_tac))
        · constructor
          · intro hu0
            exfalso
            scalar_tac
          · intro hall
            exfalso
            exact hall idx.val (by scalar_tac) (by rw [hmv_get, hcase])
        · scalar_tac
      · step*
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · scalar_tac
        · scalar_tac
        · constructor
          · intro hm1
            rcases hmat'.mp hm1 with ⟨j, hj, hjeq⟩
            exact ⟨j, by scalar_tac, hjeq⟩
          · rintro ⟨j, hj, hjeq⟩
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase] at hjeq
              cases hjeq
            · exact hmat'.mpr ⟨j, by scalar_tac, hjeq⟩
        · constructor
          · intro hd0
            exfalso
            scalar_tac
          · intro hall
            exfalso
            exact hall idx.val (by scalar_tac) (by rw [hmv_get, hcase])
        · constructor
          · intro hu0 j hj
            by_cases hj_eq : j = idx.val
            · rw [hj_eq, hmv_get, hcase]
              intro hcontra
              cases hcontra
            · exact (hunr'.mp hu0) j (by scalar_tac)
          · intro hall
            exact hunr'.mpr (fun j hj => hall j (by scalar_tac))
        · scalar_tac
    · simp only [hlt, ↓reduceIte, spec_ok]
      have hidx_eq : idx.val = verdicts.length := by scalar_tac
      rw [hidx_eq] at hsum' hmat' hdif' hunr'
      exact ⟨hsum', hmat', hdif', hunr'⟩
  · exact ⟨hidx, hsum, hmat, hdif, hunr⟩

/-- `aggregate_counts` は `verdicts.length > U32.max` のとき `none` を返し、
    それ以外のとき一意性判定に必要な集計性質（総件数・4 分類合計の一致、
    `Matched` の存在同値、`Differs` / `Unreadable` の不在同値）を満たす `some input` を返す。 -/
@[local step]
private theorem aggregate_counts_spec
    (unmutated_ok : Bool) (verdicts : Slice MbtVerdict) :
    aggregate_counts unmutated_ok verdicts ⦃ opt =>
      match opt with
      | none => U32.max < verdicts.length
      | some inp =>
          verdicts.length ≤ U32.max ∧
          inp.unmutated_ok = unmutated_ok ∧
          inp.total_traces.val = verdicts.length ∧
          inp.passed.val + inp.matched.val + inp.differs.val + inp.unreadable.val = verdicts.length ∧
          (1 ≤ inp.matched.val ↔ ∃ j : Nat, j < verdicts.length ∧ verdicts.val[j]? = some MbtVerdict.Matched) ∧
          (inp.differs.val = 0 ↔ ∀ j : Nat, j < verdicts.length → verdicts.val[j]? ≠ some MbtVerdict.Differs) ∧
          (inp.unreadable.val = 0 ↔ ∀ j : Nat, j < verdicts.length → verdicts.val[j]? ≠ some MbtVerdict.Unreadable) ⦄ := by
  unfold aggregate_counts
  step as ⟨imax, himax⟩
  have hmax : core.num.U32.MAX.val = U32.max := by
    simp [core.num.U32.MAX, U32.max, U32.rMax, U32.numBits]
  have himax_eq : imax.val = U32.max := by
    rw [himax]
    scalar_tac
  by_cases hgt : Slice.len verdicts > imax
  · simp only [hgt, ↓reduceIte, spec_ok]
    scalar_tac
  · simp only [hgt, ↓reduceIte]
    have hbound : verdicts.length ≤ U32.max := by scalar_tac
    have hmat0 : 1 ≤ (0#u32).val ↔ ∃ j : Nat, j < (0#usize).val ∧ verdicts.val[j]? = some MbtVerdict.Matched := by
      constructor
      · intro h; scalar_tac
      · rintro ⟨j, hj, _⟩; scalar_tac
    have hdif0 : (0#u32).val = 0 ↔ ∀ j : Nat, j < (0#usize).val → verdicts.val[j]? ≠ some MbtVerdict.Differs := by
      constructor
      · intro _ j hj; scalar_tac
      · intro _; rfl
    have hunr0 : (0#u32).val = 0 ↔ ∀ j : Nat, j < (0#usize).val → verdicts.val[j]? ≠ some MbtVerdict.Unreadable := by
      constructor
      · intro _ j hj; scalar_tac
      · intro _; rfl
    step with aggregate_counts_loop_spec as ⟨p, m, d, u, hsum, hmat, hdif, hunr⟩
    step as ⟨tot, htot⟩
    step with trace_order_input_new_spec as ⟨toi, htoi⟩
    simp only [htoi]
    refine ⟨hbound, trivial, ?_, hsum, hmat, hdif, hunr⟩
    scalar_tac

/-- `TraceOrderVerdict::is_unique` は `Unique` のときだけ `true` を返す。

非形式の証明の筋:
`TraceOrderVerdict` の 7 構成子すべてについて場合分けすると、`Unique` だけが `ok true` を返し、
残り 6 構成子は `ok false` を返す。

Quint: models/tooling/mutate_model_trace_order.qnt :: verdictIsUniqueMatchesFlag -/
@[step]
theorem verdictIsUniqueMatchesFlag (v : TraceOrderVerdict) :
    TraceOrderVerdict.is_unique v ⦃ b => b = true ↔ v = TraceOrderVerdict.Unique ⦄ := by
  cases v <;> simp [TraceOrderVerdict.is_unique]

/-- 変異トレースの読込順一意性判定が `Unique`（`is_unique = true`）を返すのは、
    未変異成功・非空トレース・件数一致・判読不能 0 件・宣言外食い違い 0 件・一致 1 件以上の
    全 6 条件が成立するとき、かつそのときに限る。

非形式の証明の筋:
`decide_unique_iff_private` で `decide input` が `Unique` を返す必要十分条件が全 6 条件であることを示し、
続けて `verdictIsUniqueMatchesFlag` と合成して `is_unique = true` との双方向同値を得る。

Quint: models/tooling/mutate_model_trace_order.qnt :: uniqueIffAllConditionsHold -/
@[step]
theorem uniqueIffAllConditionsHold (input : TraceOrderInput) :
    (do
      let v ← mutate_model.trace_order.decide.decide input
      TraceOrderVerdict.is_unique v) ⦃ b =>
      b = true ↔
        (input.unmutated_ok = true ∧
          0 < input.total_traces.val ∧
          input.passed.val + input.matched.val + input.differs.val + input.unreadable.val =
            input.total_traces.val ∧
          input.unreadable.val = 0 ∧
          input.differs.val = 0 ∧
          1 ≤ input.matched.val) ⦄ := by
  step with decide_unique_iff_private as ⟨v, hv⟩
  step with verdictIsUniqueMatchesFlag as ⟨b, hb⟩
  exact hb.trans hv

/-- 未変異モデルの MBT が失敗しているときは、他の計数にかかわらず必ず `UnmutatedFailed` を返す。

非形式の証明の筋:
`decide` の先頭分岐 `if input.unmutated_ok` に対して `input.unmutated_ok = false` を代入すると、
直ちに `ok TraceOrderVerdict.UnmutatedFailed` へ簡約される。

Quint: models/tooling/mutate_model_trace_order.qnt :: unmutatedFailedRejects -/
@[step]
theorem unmutatedFailedRejects (input : TraceOrderInput) (hfail : input.unmutated_ok = false) :
    mutate_model.trace_order.decide.decide input ⦃ v => v = TraceOrderVerdict.UnmutatedFailed ⦄ := by
  unfold mutate_model.trace_order.decide.decide
  rw [hfail]
  simp

/-- 判読不能トレースまたは宣言外の食い違いトレースが 1 件以上あるときは、決して `is_unique = true` にならない。

非形式の証明の筋:
`uniqueIffAllConditionsHold` から `b = true` ならば `unreadable = 0 ∧ differs = 0` が導かれるため、
`0 < unreadable ∨ 0 < differs` の前提と矛盾し `b = false` が従う。

Quint: models/tooling/mutate_model_trace_order.qnt :: unreadableOrDiffersNeverUnique -/
@[step]
theorem unreadableOrDiffersNeverUnique
    (input : TraceOrderInput)
    (hbad : 0 < input.unreadable.val ∨ 0 < input.differs.val) :
    (do
      let v ← mutate_model.trace_order.decide.decide input
      TraceOrderVerdict.is_unique v) ⦃ b => b = false ⦄ := by
  step with decide_unique_iff_private as ⟨v, hv⟩
  step with verdictIsUniqueMatchesFlag as ⟨b, hb⟩
  cases hbval : b
  · rfl
  · exfalso
    have hall := (hb.trans hv).mp hbval
    rcases hbad with hunr | hdif
    · scalar_tac
    · scalar_tac

/-- 全トレースの分類列 `verdicts` に対する `decide_verdicts` が `Unique`（`is_unique = true`）を返すのは、
    未変異成功・非空かつ `U32.max` 以下の件数・少なくとも 1 件の `Matched`・
    全要素が `Differs` でも `Unreadable` でもないことのすべてが成立するとき、かつそのときに限る。

非形式の証明の筋:
`aggregate_counts_spec` で `none`（`verdicts.length > U32.max`）の場合は `CountMismatch`（`is_unique = false`）、
`some inp` の場合は `decide_unique_iff_private` と `verdictIsUniqueMatchesFlag` を合成して全条件の双方向同値を得る。

Quint: models/tooling/mutate_model_trace_order.qnt :: verdictListUniqueIffEveryTraceValid -/
@[step]
theorem verdictListUniqueIffEveryTraceValid
    (unmutated_ok : Bool) (verdicts : Slice MbtVerdict) :
    (do
      let v ← decide_verdicts unmutated_ok verdicts
      TraceOrderVerdict.is_unique v) ⦃ b =>
      b = true ↔
        (unmutated_ok = true ∧
          0 < verdicts.length ∧
          verdicts.length ≤ U32.max ∧
          (∃ j : Nat, j < verdicts.length ∧ verdicts.val[j]? = some MbtVerdict.Matched) ∧
          (∀ j : Nat, j < verdicts.length →
            verdicts.val[j]? ≠ some MbtVerdict.Differs ∧
            verdicts.val[j]? ≠ some MbtVerdict.Unreadable)) ⦄ := by
  unfold decide_verdicts
  step with aggregate_counts_spec as ⟨opt, hopt⟩
  cases opt with
  | none =>
    step with verdictIsUniqueMatchesFlag as ⟨b, hb⟩
    constructor
    · intro hbtrue
      have hcontra := hb.mp hbtrue
      cases hcontra
    · rintro ⟨_, _, hle, _, _⟩
      exfalso
      scalar_tac
  | some inp =>
    rcases hopt with ⟨hbound, huok, htot, hsum, hmat, hdif, hunr⟩
    step with decide_unique_iff_private as ⟨v, hv⟩
    step with verdictIsUniqueMatchesFlag as ⟨b, hb⟩
    have hiff := hb.trans hv
    constructor
    · intro hbtrue
      rcases hiff.mp hbtrue with ⟨hu, hpos, _, hunr0, hdif0, hmat1⟩
      refine ⟨?_, ?_, hbound, hmat.mp hmat1, ?_⟩
      · rw [← huok]; exact hu
      · rw [← htot]; exact hpos
      · intro j hj
        exact ⟨hdif.mp hdif0 j hj, hunr.mp hunr0 j hj⟩
    · rintro ⟨hu, hpos, _, hmatEx, hallValid⟩
      apply hiff.mpr
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [huok]; exact hu
      · rw [htot]; exact hpos
      · rw [htot]; exact hsum
      · exact hunr.mpr (fun j hj => (hallValid j hj).2)
      · exact hdif.mpr (fun j hj => (hallValid j hj).1)
      · exact hmat.mpr hmatEx

/-! ### 充足証人例（前提が非空であることの確認） -/

/-- 正常に `Unique` と判定される具体入力の証人。 -/
example :
    ∃ input : TraceOrderInput,
      input.unmutated_ok = true ∧
      0 < input.total_traces.val ∧
      input.passed.val + input.matched.val + input.differs.val + input.unreadable.val =
        input.total_traces.val ∧
      input.unreadable.val = 0 ∧
      input.differs.val = 0 ∧
      1 ≤ input.matched.val :=
  ⟨{ unmutated_ok := true, total_traces := 2#u32, passed := 1#u32, matched := 1#u32,
     differs := 0#u32, unreadable := 0#u32 },
   by decide⟩

/-- `unmutatedFailedRejects` の前提を満たす具体入力の証人。 -/
example : ∃ input : TraceOrderInput, input.unmutated_ok = false :=
  ⟨{ unmutated_ok := false, total_traces := 1#u32, passed := 0#u32, matched := 1#u32,
     differs := 0#u32, unreadable := 0#u32 },
   rfl⟩

/-- `unreadableOrDiffersNeverUnique` の前提を満たす具体入力の証人。 -/
example : ∃ input : TraceOrderInput, 0 < input.unreadable.val ∨ 0 < input.differs.val :=
  ⟨{ unmutated_ok := true, total_traces := 1#u32, passed := 0#u32, matched := 0#u32,
     differs := 1#u32, unreadable := 0#u32 },
   Or.inr (by decide)⟩

end fraktory_tool_decision.MutateModelTraceOrder
