import FraktoryVerification.Generated.FraktoryDomain
import FraktoryVerification.Attractor.Bytes
import FraktoryVerification.Quint.Generated.ValueRules
open Aeneas Aeneas.Std Result

/-!
`Shape::handler_type`（Attractor §2.8 の全 9 種の形から組み込み handler への対応）が、
どの値でも panic せず、仕様の対応表および Quint 仕様（`ValueRules.lean`）と一致し、
全単射かつ終端の対応を保つことを示す。

`Shape::parse_bytes` と `Shape::as_bytes`（9 つの綴り）については、どの入力でも panic せず、
仕様の綴り表と完全に一致し、ラウンドトリップ・単射性・全射性・空入力および未知入力の拒否を満たすことを示す。
-/

namespace fraktory_domain

open attractor.shape attractor.handler.built_in_handler_type

/-- 仕様（Attractor §2.8）の対応表。Rust の関数を参照せず、ここに直接書く。Rust の側を壊すと証明が落ちる。 -/
def expectedHandlerType : Shape → BuiltInHandlerType
  | .Mdiamond => .Start
  | .Msquare => .Exit
  | .Box => .Codergen
  | .Hexagon => .WaitHuman
  | .Diamond => .Conditional
  | .Component => .Parallel
  | .Tripleoctagon => .ParallelFanIn
  | .Parallelogram => .Tool
  | .House => .StackManagerLoop

/-- Aeneas 生成の `Shape` を Quint 仕様（`ValueRules.lean`）の `Shape` へ写す。 -/
def toQuintShape : Shape → Quint.ValueRules.Gen.Shape
  | .Mdiamond => .Mdiamond
  | .Msquare => .Msquare
  | .Box => .Box
  | .Hexagon => .Hexagon
  | .Diamond => .Diamond
  | .Component => .Component
  | .Tripleoctagon => .Tripleoctagon
  | .Parallelogram => .Parallelogram
  | .House => .House

/-- Aeneas 生成の `BuiltInHandlerType` を Quint 仕様（`ValueRules.lean`）の `BuiltInHandlerType` へ写す。 -/
def toQuintHandlerType : BuiltInHandlerType → Quint.ValueRules.Gen.BuiltInHandlerType
  | .Start => .Start
  | .Exit => .Exit
  | .Codergen => .Codergen
  | .WaitHuman => .WaitHuman
  | .Conditional => .Conditional
  | .Parallel => .Parallel
  | .ParallelFanIn => .ParallelFanIn
  | .Tool => .Tool
  | .StackManagerLoop => .StackManagerLoop

-- [lean->req~attractor-shape-handler-type~1]
/-- `Shape::handler_type` は panic せず、Attractor §2.8 の対応表の値を返す。 -/
@[step]
theorem Shape.handler_type_spec (s : Shape) :
    Shape.handler_type s ⦃ h => h = expectedHandlerType s ⦄ := by
  cases s <;> simp only [Shape.handler_type, expectedHandlerType, WP.spec_ok]

/-- `Shape::handler_type` の結果は対応表を `ok` で包んだものそのもの。下の系はこの形から導く。 -/
theorem Shape.handler_type_eq (s : Shape) :
    Shape.handler_type s = ok (expectedHandlerType s) := by
  cases s <;> rfl

-- [lean->req~attractor-shape-handler-type~1]
/-- `Shape::handler_type` は panic せず、Quint 仕様（`ValueRules.lean` の `handlerTypeOfShape`）と一致する。 -/
theorem Shape.handler_type_matches_quint (s : Shape) :
    Shape.handler_type s ⦃ h =>
      toQuintHandlerType h = Quint.ValueRules.Gen.handlerTypeOfShape (toQuintShape s) ⦄ := by
  cases s <;>
    simp only [Shape.handler_type, toQuintHandlerType, toQuintShape,
      Quint.ValueRules.Gen.handlerTypeOfShape, WP.spec_ok]

-- [lean->req~attractor-shape-handler-type~1]
/-- 単射: 異なる形が同じ組み込み handler に対応することはない（Quint の `shapeMappingIsBijective`）。 -/
theorem Shape.handler_type_injective (s₁ s₂ : Shape)
    (h : Shape.handler_type s₁ = Shape.handler_type s₂) : s₁ = s₂ := by
  rw [Shape.handler_type_eq, Shape.handler_type_eq, ok.injEq] at h
  cases s₁ <;> cases s₂ <;> first | rfl | cases h

-- [lean->req~attractor-shape-handler-type~1]
/-- 全射: すべての組み込み handler に対応する形が存在する（Quint の `shapeMappingIsBijective`）。 -/
theorem Shape.handler_type_surjective (h : BuiltInHandlerType) :
    ∃ s : Shape, Shape.handler_type s = ok h := by
  cases h
  · exact ⟨.Mdiamond, rfl⟩
  · exact ⟨.Msquare, rfl⟩
  · exact ⟨.Box, rfl⟩
  · exact ⟨.Hexagon, rfl⟩
  · exact ⟨.Diamond, rfl⟩
  · exact ⟨.Component, rfl⟩
  · exact ⟨.Tripleoctagon, rfl⟩
  · exact ⟨.Parallelogram, rfl⟩
  · exact ⟨.House, rfl⟩

-- [lean->req~attractor-shape-handler-type~1]
/-- 開始 handler（`Start`）に対応するのは `Mdiamond` だけ（Quint の `terminalHandlersComeFromTerminalShapes`）。 -/
theorem Shape.handler_type_start_iff (s : Shape) :
    Shape.handler_type s = ok .Start ↔ s = .Mdiamond := by
  rw [Shape.handler_type_eq, ok.injEq]
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

-- [lean->req~attractor-shape-handler-type~1]
/-- 終了 handler（`Exit`）に対応するのは `Msquare` だけ（Quint の `terminalHandlersComeFromTerminalShapes`）。 -/
theorem Shape.handler_type_exit_iff (s : Shape) :
    Shape.handler_type s = ok .Exit ↔ s = .Msquare := by
  rw [Shape.handler_type_eq, ok.injEq]
  cases s <;> constructor <;> intro h <;> first | rfl | cases h

end fraktory_domain

namespace fraktory_domain.attractor.shape

open parse_shape_error

/-- 仕様（Attractor §2.8）の綴りのバイト列。
Rust 側の定数を参照せず直接定義し、Rust 側の綴りが壊れたときに証明が落ちるようにする。 -/
def expectedBytes : Shape → List Std.U8
  | .Mdiamond => [77#u8, 100#u8, 105#u8, 97#u8, 109#u8, 111#u8, 110#u8, 100#u8]
  | .Msquare => [77#u8, 115#u8, 113#u8, 117#u8, 97#u8, 114#u8, 101#u8]
  | .Box => [98#u8, 111#u8, 120#u8]
  | .Hexagon => [104#u8, 101#u8, 120#u8, 97#u8, 103#u8, 111#u8, 110#u8]
  | .Diamond => [100#u8, 105#u8, 97#u8, 109#u8, 111#u8, 110#u8, 100#u8]
  | .Component => [99#u8, 111#u8, 109#u8, 112#u8, 111#u8, 110#u8, 101#u8, 110#u8, 116#u8]
  | .Tripleoctagon => [116#u8, 114#u8, 105#u8, 112#u8, 108#u8, 101#u8, 111#u8, 99#u8, 116#u8, 97#u8, 103#u8, 111#u8, 110#u8]
  | .Parallelogram => [112#u8, 97#u8, 114#u8, 97#u8, 108#u8, 108#u8, 101#u8, 108#u8, 111#u8, 103#u8, 114#u8, 97#u8, 109#u8]
  | .House => [104#u8, 111#u8, 117#u8, 115#u8, 101#u8]

private theorem mdiamond_val : MDIAMOND.val = expectedBytes .Mdiamond := by
  simp [MDIAMOND, expectedBytes]

private theorem msquare_val : MSQUARE.val = expectedBytes .Msquare := by
  simp [MSQUARE, expectedBytes]

private theorem box_val : BOX.val = expectedBytes .Box := by
  simp [BOX, expectedBytes]

private theorem hexagon_val : HEXAGON.val = expectedBytes .Hexagon := by
  simp [HEXAGON, expectedBytes]

private theorem diamond_val : DIAMOND.val = expectedBytes .Diamond := by
  simp [DIAMOND, expectedBytes]

private theorem component_val : COMPONENT.val = expectedBytes .Component := by
  simp [COMPONENT, expectedBytes]

private theorem tripleoctagon_val : TRIPLEOCTAGON.val = expectedBytes .Tripleoctagon := by
  simp [TRIPLEOCTAGON, expectedBytes]

private theorem parallelogram_val : PARALLELOGRAM.val = expectedBytes .Parallelogram := by
  simp [PARALLELOGRAM, expectedBytes]

private theorem house_val : HOUSE.val = expectedBytes .House := by
  simp [HOUSE, expectedBytes]

private theorem expectedBytes_injective {s₁ s₂ : Shape}
    (h : expectedBytes s₁ = expectedBytes s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> first | rfl | (simp [expectedBytes] at h)

private theorem expectedBytes_ne_nil (s : Shape) : expectedBytes s ≠ [] := by
  cases s <;> simp [expectedBytes]

/-! 非形式の筋: 全 9 バリアントを場合分けし、`as_bytes` がそれぞれ対応する `expectedBytes` を
panic せずに返すことを示す。 -/
/-- `Shape::as_bytes` は panic せず、仕様の綴りのバイト列を返す。 -/
@[step]
theorem Shape.as_bytes_spec (s : Shape) :
    Shape.as_bytes s ⦃ b => b.val = expectedBytes s ⦄ := by
  cases s <;> simp [Shape.as_bytes, mdiamond_val, msquare_val, box_val, hexagon_val, diamond_val,
    component_val, tripleoctagon_val, parallelogram_val, house_val]

/-! 非形式の筋: `as_bytes` の出力スライスが等しければその `.val` も等しく、`expectedBytes` の単射性から元のバリアントも一致する。 -/
/-- `Shape::as_bytes` は単射である。 -/
theorem Shape.as_bytes_injective (s₁ s₂ : Shape)
    (h : Shape.as_bytes s₁ = Shape.as_bytes s₂) : s₁ = s₂ := by
  cases s₁ <;> cases s₂ <;> first | rfl | (
    simp only [Shape.as_bytes, ok.injEq] at h
    have hval := congrArg Slice.val h
    simp [MDIAMOND, MSQUARE, BOX, HEXAGON, DIAMOND, COMPONENT,
      TRIPLEOCTAGON, PARALLELOGRAM, HOUSE] at hval)

/-! 非形式の筋: `parse_bytes` は先頭で空スライスなら `Err Empty` を返し、
そうでなければ 9 つの綴りの定数と `bytes::equal` で順に照合して一致したバリアントを `Ok` で返し、
いずれにも一致しなければ `Err UnlistedName` を返す。 -/
/-- `Shape::parse_bytes` はどのバイト列でも panic せず、仕様の綴りだけを受理し、
空入力は `Empty`、その他の入力は `UnlistedName` で拒否する。 -/
@[step]
theorem Shape.parse_bytes_spec (bytes : Slice Std.U8) :
    Shape.parse_bytes bytes ⦃ r =>
      match r with
      | .Ok s => bytes.val = expectedBytes s
      | .Err .Empty => bytes.val = []
      | .Err .UnlistedName => bytes.val ≠ [] ∧ ∀ s, bytes.val ≠ expectedBytes s ⦄ := by
  unfold Shape.parse_bytes
  step as ⟨ bEmpty, hbEmpty ⟩
  split
  · rename_i hEmpty
    simp only [WP.spec_ok]
    exact List.eq_nil_of_length_eq_zero (hbEmpty.mp hEmpty)
  · rename_i hNotEmpty
    have hne : bytes.val ≠ [] := by
      intro hnil
      have hlen : bytes.length = 0 := by simp [Slice.length, hnil]
      exact hNotEmpty (hbEmpty.mpr hlen)
    step as ⟨ b1, hb1 ⟩
    split
    · rename_i h1
      simp only [WP.spec_ok]
      rw [hb1.mp h1, mdiamond_val]
    · rename_i h1
      step as ⟨ b2, hb2 ⟩
      split
      · rename_i h2
        simp only [WP.spec_ok]
        rw [hb2.mp h2, msquare_val]
      · rename_i h2
        step as ⟨ b3, hb3 ⟩
        split
        · rename_i h3
          simp only [WP.spec_ok]
          rw [hb3.mp h3, box_val]
        · rename_i h3
          step as ⟨ b4, hb4 ⟩
          split
          · rename_i h4
            simp only [WP.spec_ok]
            rw [hb4.mp h4, hexagon_val]
          · rename_i h4
            step as ⟨ b5, hb5 ⟩
            split
            · rename_i h5
              simp only [WP.spec_ok]
              rw [hb5.mp h5, diamond_val]
            · rename_i h5
              step as ⟨ b6, hb6 ⟩
              split
              · rename_i h6
                simp only [WP.spec_ok]
                rw [hb6.mp h6, component_val]
              · rename_i h6
                step as ⟨ b7, hb7 ⟩
                split
                · rename_i h7
                  simp only [WP.spec_ok]
                  rw [hb7.mp h7, tripleoctagon_val]
                · rename_i h7
                  step as ⟨ b8, hb8 ⟩
                  split
                  · rename_i h8
                    simp only [WP.spec_ok]
                    rw [hb8.mp h8, parallelogram_val]
                  · rename_i h8
                    step as ⟨ b9, hb9 ⟩
                    split
                    · rename_i h9
                      simp only [WP.spec_ok]
                      rw [hb9.mp h9, house_val]
                    · rename_i h9
                      simp only [WP.spec_ok]
                      refine ⟨hne, ?_⟩
                      intro s hs
                      cases s
                      · exact h1 (hb1.mpr (by rw [hs, mdiamond_val]))
                      · exact h2 (hb2.mpr (by rw [hs, msquare_val]))
                      · exact h3 (hb3.mpr (by rw [hs, box_val]))
                      · exact h4 (hb4.mpr (by rw [hs, hexagon_val]))
                      · exact h5 (hb5.mpr (by rw [hs, diamond_val]))
                      · exact h6 (hb6.mpr (by rw [hs, component_val]))
                      · exact h7 (hb7.mpr (by rw [hs, tripleoctagon_val]))
                      · exact h8 (hb8.mpr (by rw [hs, parallelogram_val]))
                      · exact h9 (hb9.mpr (by rw [hs, house_val]))

/-! 非形式の筋: `parse_bytes_spec` に単調性を適用し、`Ok s'` 以外の分岐が `expectedBytes s` の仮定に矛盾することから `s' = s` を導く。 -/
/-- 仕様の 9 つの綴りは panic せず対応する `Shape` として必ず受理される。 -/
theorem Shape.parse_bytes_accepts_known (s : Shape) (bytes : Slice Std.U8)
    (h : bytes.val = expectedBytes s) :
    Shape.parse_bytes bytes ⦃ r => r = .Ok s ⦄ := by
  apply WP.spec_mono (Shape.parse_bytes_spec bytes)
  intro r hr
  cases r with
  | Ok s' =>
    have heq : expectedBytes s = expectedBytes s' := by rw [← h, hr]
    rw [expectedBytes_injective heq]
  | Err err =>
    cases err with
    | Empty => exact False.elim (expectedBytes_ne_nil s (by rw [← h, hr]))
    | UnlistedName => exact False.elim (hr.2 s h)

/-! 非形式の筋: `parse_bytes_spec` を空スライスに適用すると、`Ok` と `UnlistedName` はどちらも `bytes.val ≠ []` を要求して矛盾するため `Err Empty` のみが残る。 -/
/-- 空バイト列は panic せず必ず `ParseShapeError.Empty` で拒否される。 -/
theorem Shape.parse_bytes_rejects_empty (bytes : Slice Std.U8) (h : bytes.val = []) :
    Shape.parse_bytes bytes ⦃ r => r = .Err .Empty ⦄ := by
  apply WP.spec_mono (Shape.parse_bytes_spec bytes)
  intro r hr
  cases r with
  | Ok s => exact False.elim (expectedBytes_ne_nil s (by rw [← hr, h]))
  | Err err =>
    cases err with
    | Empty => rfl
    | UnlistedName => exact False.elim (hr.1 h)

/-! 非形式の筋: `parse_bytes_spec` を非空かつ表外のバイト列に適用すると、`Ok` と `Empty` が仮定に矛盾するため `Err UnlistedName` のみが残る。 -/
/-- 非空かつ綴りの表に無いバイト列は panic せず必ず `ParseShapeError.UnlistedName` で拒否される。 -/
theorem Shape.parse_bytes_rejects_unlisted (bytes : Slice Std.U8)
    (hne : bytes.val ≠ []) (hunlisted : ∀ s, bytes.val ≠ expectedBytes s) :
    Shape.parse_bytes bytes ⦃ r => r = .Err .UnlistedName ⦄ := by
  apply WP.spec_mono (Shape.parse_bytes_spec bytes)
  intro r hr
  cases r with
  | Ok s => exact False.elim (hunlisted s hr)
  | Err err =>
    cases err with
    | Empty => exact False.elim (hne hr)
    | UnlistedName => rfl

/-! 非形式の筋: `as_bytes_spec` で得た綴りのスライスに `parse_bytes_accepts_known` を適用してラウンドトリップを示す。 -/
/-- 全バリアントについて `parse_bytes (as_bytes s) = Ok s`（ラウンドトリップ）が panic せずに成り立つ。 -/
theorem Shape.parse_bytes_roundtrip (s : Shape) :
    (do let b ← Shape.as_bytes s; Shape.parse_bytes b) ⦃ r => r = .Ok s ⦄ := by
  step as ⟨ b, hb ⟩
  exact Shape.parse_bytes_accepts_known s b hb

/-! 非形式の筋: 同じ `s` へ受理される 2 つのスライスはどちらも `expectedBytes s` に等しい。 -/
/-- 単射性: 同じ `Shape` を返す 2 つのバイト列は一致する。 -/
theorem Shape.parse_bytes_injective (b₁ b₂ : Slice Std.U8) (s : Shape)
    (h₁ : Shape.parse_bytes b₁ = ok (.Ok s))
    (h₂ : Shape.parse_bytes b₂ = ok (.Ok s)) :
    b₁.val = b₂.val := by
  have hs₁ := Shape.parse_bytes_spec b₁
  have hs₂ := Shape.parse_bytes_spec b₂
  rw [h₁, WP.spec_ok] at hs₁
  rw [h₂, WP.spec_ok] at hs₂
  rw [hs₁, hs₂]

/-! 非形式の筋: 各バリアントに対応する綴りの定数を証人として構成し、`parse_bytes_accepts_known` で受理を示す。 -/
/-- 全射性: すべての `Shape` に対して、それを返すバイト列が存在する。 -/
theorem Shape.parse_bytes_surjective (s : Shape) :
    ∃ b : Slice Std.U8, Shape.parse_bytes b ⦃ r => r = .Ok s ⦄ := by
  cases s
  · exact ⟨MDIAMOND, Shape.parse_bytes_accepts_known .Mdiamond MDIAMOND mdiamond_val⟩
  · exact ⟨MSQUARE, Shape.parse_bytes_accepts_known .Msquare MSQUARE msquare_val⟩
  · exact ⟨BOX, Shape.parse_bytes_accepts_known .Box BOX box_val⟩
  · exact ⟨HEXAGON, Shape.parse_bytes_accepts_known .Hexagon HEXAGON hexagon_val⟩
  · exact ⟨DIAMOND, Shape.parse_bytes_accepts_known .Diamond DIAMOND diamond_val⟩
  · exact ⟨COMPONENT, Shape.parse_bytes_accepts_known .Component COMPONENT component_val⟩
  · exact ⟨TRIPLEOCTAGON, Shape.parse_bytes_accepts_known .Tripleoctagon TRIPLEOCTAGON tripleoctagon_val⟩
  · exact ⟨PARALLELOGRAM, Shape.parse_bytes_accepts_known .Parallelogram PARALLELOGRAM parallelogram_val⟩
  · exact ⟨HOUSE, Shape.parse_bytes_accepts_known .House HOUSE house_val⟩

end fraktory_domain.attractor.shape
