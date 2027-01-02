import FraktoryVerification.Tooling.Gate
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-tool-decision/src/package_cohesion` の証明

追跡しているパスを、入口、単体テスト、親、末端、対象外の5つに分ける判断（#285）の証明。

翻訳元の Quint のモデルは `models/tooling/package_cohesion.qnt` で、定理の名前はその不変条件の名前に合わせる。
各定理の `Quint:` の行が、対応する不変条件を指す。モデルはパスをディレクトリの列で表し、ここではバイト列で表す。
区切りの `/` を両側に付けた `/src/` が、パスの途中の `src` というディレクトリにあたる。

分類の規則（`RoleRule`）とルートの欠け（`MissingRoot`、`NoSource`）は、Rust の関数を参照せずにここに直接書く。
Rust の側を壊すと証明が落ちるようにするためである。
-/

namespace fraktory_tool_decision.PackageCohesion

open package_cohesion.classify package_cohesion.inventory_gap package_cohesion.role package_cohesion.source_root
  package_cohesion.tracked_path

/-- パスのバイト列。 -/
abbrev Bytes := List Std.U8

/-- ルートの名前と、その後の `/`。 -/
def rootDir : SourceRoot → Bytes
  | .Crates => [99#u8, 114#u8, 97#u8, 116#u8, 101#u8, 115#u8, 47#u8] -- crates/
  | .Tools => [116#u8, 111#u8, 111#u8, 108#u8, 115#u8, 47#u8] -- tools/
  | .Xtask => [120#u8, 116#u8, 97#u8, 115#u8, 107#u8, 47#u8] -- xtask/

def srcSegment : Bytes := [47#u8, 115#u8, 114#u8, 99#u8, 47#u8] -- /src/

def rsSuffix : Bytes := [46#u8, 114#u8, 115#u8] -- .rs

def testSuffix : Bytes := [95#u8, 116#u8, 101#u8, 115#u8, 116#u8, 46#u8, 114#u8, 115#u8] -- _test.rs

-- /src/lib.rs
def libEntry : Bytes := [47#u8, 115#u8, 114#u8, 99#u8, 47#u8, 108#u8, 105#u8, 98#u8, 46#u8, 114#u8, 115#u8]

-- /src/main.rs
def mainEntry : Bytes := [47#u8, 115#u8, 114#u8, 99#u8, 47#u8, 109#u8, 97#u8, 105#u8, 110#u8, 46#u8, 114#u8, 115#u8]

/-- `p` はルート `r` の下にある。 -/
def Under (r : SourceRoot) (p : Bytes) : Prop := rootDir r <+: p

/-- 3つのルートのどれかの下の、`src` の下にある `.rs`。`src` の深さは問わない。 -/
def RustSource (p : Bytes) : Prop :=
  (Under .Crates p ∨ Under .Tools p ∨ Under .Xtask p) ∧ rsSuffix <:+ p ∧ srcSegment <:+: p

/-- `src` の直下の `lib.rs` か `main.rs`。 -/
def EntryPath (p : Bytes) : Prop := libEntry <:+ p ∨ mainEntry <:+ p

/-- 名前が `_test.rs` で終わる。 -/
def TestPath (p : Bytes) : Prop := testSuffix <:+ p

/-- `p` から `.rs` を除いた名前のディレクトリに、`other` がある。 -/
def InDirectoryOf (p other : Bytes) : Prop := 3 ≤ p.length ∧ p.take (p.length - 3) ++ [47#u8] <+: other

/-- 追跡しているパスのどれかが、`p` と同じ名前のディレクトリにある。 -/
def HasDirectory (p : Bytes) (all : List Bytes) : Prop := ∃ other ∈ all, InDirectoryOf p other

/-- 役割ごとの規則。 -/
def RoleRule (p : Bytes) (all : List Bytes) : Role → Prop
  | .Entry => RustSource p ∧ EntryPath p
  | .UnitTest => RustSource p ∧ ¬ EntryPath p ∧ TestPath p
  | .Parent => RustSource p ∧ ¬ EntryPath p ∧ ¬ TestPath p ∧ HasDirectory p all
  | .Leaf => RustSource p ∧ ¬ EntryPath p ∧ ¬ TestPath p ∧ ¬ HasDirectory p all
  | .Outside => ¬ RustSource p

/-- ルート `r` の下に、追跡しているパスが無い。 -/
def MissingRoot (r : SourceRoot) (all : List Bytes) : Prop := ¬ ∃ p ∈ all, Under r p

/-- ルート `r` の `src` の下に、`.rs` が無い。 -/
def NoSource (r : SourceRoot) (all : List Bytes) : Prop := ¬ ∃ p ∈ all, Under r p ∧ RustSource p

instance (r : SourceRoot) (p : Bytes) : Decidable (Under r p) := by unfold Under; infer_instance
instance (p : Bytes) : Decidable (RustSource p) := by unfold RustSource; infer_instance
instance (p : Bytes) : Decidable (EntryPath p) := by unfold EntryPath; infer_instance
instance (p : Bytes) : Decidable (TestPath p) := by unfold TestPath; infer_instance
instance (p other : Bytes) : Decidable (InDirectoryOf p other) := by unfold InDirectoryOf; infer_instance
instance (p : Bytes) (all : List Bytes) : Decidable (HasDirectory p all) := by unfold HasDirectory; infer_instance
instance (r : SourceRoot) (all : List Bytes) : Decidable (MissingRoot r all) := by unfold MissingRoot; infer_instance
instance (r : SourceRoot) (all : List Bytes) : Decidable (NoSource r all) := by unfold NoSource; infer_instance
instance (p : Bytes) (all : List Bytes) (r : Role) : Decidable (RoleRule p all r) := by
  cases r <;> unfold RoleRule <;> infer_instance

/-- 追跡しているパスのバイト列。 -/
def paths (tracked : Slice TrackedPath) : List Bytes := tracked.val.map (·.bytes.val)

abbrev Classification := core.result.Result (alloc.vec.Vec Role) InventoryGap

/-- 結果が、`tracked` の同じ位置にあるパス `p` に役割 `r` を付けている。 -/
def Assigns (tracked : Slice TrackedPath) (result : Classification) (p : Bytes) (r : Role) : Prop :=
  ∃ (roles : alloc.vec.Vec Role) (i : Nat), result = .Ok roles ∧ (paths tracked)[i]? = some p ∧ roles.val[i]? = some r

/-! ## バイト列の補題 -/

theorem holdsAt_iff {text pattern : Bytes} {i : Nat} (h : pattern ≠ []) :
    Gate.HoldsAt text i pattern ↔ pattern <+: text.drop i := by
  have hpos : 0 < pattern.length := List.length_pos_iff.mpr h
  unfold Gate.HoldsAt Gate.HoldsRangeAt
  rw [List.prefix_iff_getElem]
  constructor
  · rintro ⟨_, _, hlen, hall⟩
    refine ⟨by simp only [List.length_drop]; omega, fun k hk => ?_⟩
    rw [List.getElem_drop]
    simpa using (hall k (by omega) (by omega) (by omega)).symm
  · rintro ⟨hlen, hall⟩
    simp only [List.length_drop] at hlen
    refine ⟨by omega, by omega, by omega, fun k ht hp hk => ?_⟩
    have hkp : k < pattern.length := by omega
    have := hall k hkp
    rw [List.getElem_drop] at this
    simpa using this.symm

theorem suffix_iff_drop {s l : Bytes} (h : s.length ≤ l.length) : s <:+ l ↔ s <+: l.drop (l.length - s.length) := by
  rw [List.suffix_iff_eq_drop]
  constructor
  · intro heq
    exact heq ▸ List.prefix_refl _
  · intro hp
    exact hp.eq_of_length (by simp only [List.length_drop]; omega)

theorem infix_iff_drop {s l : Bytes} : s <:+: l ↔ ∃ i, s <+: l.drop i := by
  constructor
  · rintro ⟨a, b, rfl⟩
    exact ⟨a.length, by simp⟩
  · rintro ⟨i, hp⟩
    exact hp.isInfix.trans (List.drop_suffix i l).isInfix

/-- `s` の先頭のほかに `/src/` が無ければ、`/src/` より前に何があっても、`s` で終わるかは変わらない。 -/
theorem suffix_after_src {s pre post : Bytes} (h : ¬ srcSegment <:+: s.tail) :
    s <:+ pre ++ srcSegment ++ post ↔ s <:+ srcSegment ++ post := by
  rw [List.append_assoc]
  refine ⟨fun hs => ?_, fun hs => hs.trans (List.suffix_append _ _)⟩
  rcases Nat.le_total s.length (srcSegment ++ post).length with hle | hle
  · exact List.suffix_of_suffix_length_le hs (List.suffix_append _ _) hle
  · obtain ⟨t, rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append _ _) hs hle
    cases t with
    | nil => exact List.suffix_refl _
    | cons c t => exact absurd ⟨t, post, by simp⟩ h

/-! ## 関数ごとの仕様 -/

private theorem literal_spec {n : Std.Usize} (a : Array Std.U8 n) :
    lift (Array.to_slice a) ⦃ s => s.val = a.val ⦄ := by
  simp [lift, WP.spec_ok, Array.to_slice]

private theorem starts_with_spec (path pattern : Slice Std.U8) (h : pattern.val ≠ []) :
    gate.bytes.holds_at path 0#usize pattern ⦃ b => b = true ↔ pattern.val <+: path.val ⦄ := by
  apply WP.spec_mono (Gate.holds_at_exact_spec path 0#usize pattern)
  intro b hb
  rw [hb, holdsAt_iff h]
  simp

theorem holds_spec (r : SourceRoot) (path : Slice Std.U8) :
    r.holds path ⦃ b => b = true ↔ Under r path.val ⦄ := by
  unfold SourceRoot.holds
  cases r <;>
  · apply WP.spec_bind (literal_spec _)
    intro s hs
    apply WP.spec_mono (starts_with_spec path s (by rw [hs]; simp [Array.make]))
    intro b hb
    rw [hb, hs]
    rfl

theorem in_source_root_spec (path : Slice Std.U8) :
    in_source_root path ⦃ b => b = true ↔ Under .Crates path.val ∨ Under .Tools path.val ∨ Under .Xtask path.val ⦄ := by
  unfold in_source_root
  apply WP.spec_bind (holds_spec _ _)
  intro b hb
  split
  · simp_all
  · apply WP.spec_bind (holds_spec _ _)
    intro b1 hb1
    split
    · simp_all
    · apply WP.spec_mono (holds_spec _ _)
      intro b2 hb2
      simp_all

theorem ends_with_spec (path suffix : Slice Std.U8) (h : suffix.val ≠ []) :
    ends_with path suffix ⦃ b => b = true ↔ suffix.val <:+ path.val ⦄ := by
  unfold ends_with
  dsimp only
  split
  · rename_i hle
    step as ⟨ i, hi ⟩
    apply WP.spec_mono (Gate.holds_at_exact_spec path i suffix)
    intro b hb
    rw [hb, holdsAt_iff h, suffix_iff_drop (by scalar_tac)]
    have : i.val = path.val.length - suffix.val.length := by scalar_tac
    rw [this]
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    intro hs
    have := hs.length_le
    scalar_tac

theorem src_segment_at_spec (path : Slice Std.U8) (i : Std.Usize) :
    src_segment_at path i ⦃ b => b = true ↔ srcSegment <+: path.val.drop i.val ⦄ := by
  unfold src_segment_at
  apply WP.spec_bind (literal_spec _)
  intro s hs
  apply WP.spec_mono (Gate.holds_at_exact_spec path i s)
  intro b hb
  rw [hb, holdsAt_iff (by rw [hs]; simp [Array.make]), hs]
  rfl

theorem has_src_segment_spec (path : Slice Std.U8) :
    has_src_segment path ⦃ b => b = true ↔ srcSegment <:+: path.val ⦄ := by
  unfold has_src_segment has_src_segment_loop
  simp only [infix_iff_drop]
  apply loop.spec_decr_nat (fun (i : Std.Usize) => path.length - i.val)
    (fun (i : Std.Usize) => ∀ j, j < i.val → ¬ srcSegment <+: path.val.drop j)
  · intro i hpre
    unfold has_src_segment_loop.body
    dsimp only
    split
    · apply WP.spec_bind (src_segment_at_spec path i)
      intro b hb
      split
      · simp only [WP.spec_ok, true_iff]
        exact ⟨i.val, hb.mp ‹_›⟩
      · rename_i hf
        step as ⟨ n, hn ⟩
        refine ⟨fun j hj => ?_, by scalar_tac⟩
        by_cases hji : j < i.val
        · exact hpre j hji
        · have : j = i.val := by omega
          exact this ▸ mt hb.mpr hf
    · rename_i hge
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨j, hj⟩
      by_cases hji : j < i.val
      · exact hpre j hji hj
      · rw [List.drop_eq_nil_of_le (by scalar_tac)] at hj
        simp [srcSegment] at hj
  · intro j hj
    simp at hj

@[step]
theorem as_bytes_spec (p : TrackedPath) : p.as_bytes ⦃ s => s.val = p.bytes.val ⦄ := by
  simp [TrackedPath.as_bytes, WP.spec_ok, alloc.vec.Vec.deref]

@[step]
theorem is_rust_source_spec (p : TrackedPath) :
    p.is_rust_source ⦃ b => b = true ↔ RustSource p.bytes.val ⦄ := by
  unfold TrackedPath.is_rust_source
  step as ⟨ path, hpath ⟩
  apply WP.spec_bind (in_source_root_spec path)
  intro b hb
  split
  · apply WP.spec_bind (literal_spec _)
    intro s hs
    change s.val = rsSuffix at hs
    apply WP.spec_bind (ends_with_spec path s (by rw [hs]; decide))
    intro b1 hb1
    split
    · apply WP.spec_mono (has_src_segment_spec path)
      intro b2 hb2
      simp_all [RustSource]
    · simp_all [RustSource]
  · simp_all [RustSource]

@[step]
theorem is_entry_spec (p : TrackedPath) : p.is_entry ⦃ b => b = true ↔ EntryPath p.bytes.val ⦄ := by
  unfold TrackedPath.is_entry
  step as ⟨ path, hpath ⟩
  apply WP.spec_bind (literal_spec _)
  intro s hs
  change s.val = libEntry at hs
  apply WP.spec_bind (ends_with_spec path s (by rw [hs]; decide))
  intro b hb
  split
  · simp_all [EntryPath]
  · apply WP.spec_bind (literal_spec _)
    intro s1 hs1
    change s1.val = mainEntry at hs1
    apply WP.spec_mono (ends_with_spec path s1 (by rw [hs1]; decide))
    intro b1 hb1
    simp_all [EntryPath]

@[step]
theorem is_unit_test_spec (p : TrackedPath) : p.is_unit_test ⦃ b => b = true ↔ TestPath p.bytes.val ⦄ := by
  unfold TrackedPath.is_unit_test
  step as ⟨ path, hpath ⟩
  apply WP.spec_bind (literal_spec _)
  intro s hs
  change s.val = testSuffix at hs
  apply WP.spec_mono (ends_with_spec path s (by rw [hs]; decide))
  intro b hb
  simp_all [TestPath]

@[step]
theorem is_in_directory_named_like_spec (other p : TrackedPath) :
    other.is_in_directory_named_like p ⦃ b => b = true ↔ InDirectoryOf p.bytes.val other.bytes.val ⦄ := by
  unfold TrackedPath.is_in_directory_named_like InDirectoryOf
  step as ⟨ o, ho ⟩
  step as ⟨ s, hs ⟩
  rw [← ho, ← hs]
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    scalar_tac
  · step as ⟨ e, he ⟩
    have hle : 3 ≤ s.val.length := by scalar_tac
    have he' : s.val.length - 3 = e.val := by scalar_tac
    rw [he', List.prefix_iff_getElem]
    have hlen : (s.val.take e.val ++ [47#u8]).length = e.val + 1 := by
      simp only [List.length_append, List.length_take, List.length_cons, List.length_nil]; omega
    split
    · rename_i hlt
      have hlt' : e.val < o.val.length := by scalar_tac
      step as ⟨ c, hc ⟩
      split
      · rename_i h47
        apply WP.spec_mono (Gate.holds_range_at_exact_spec o 0#usize s 0#usize e)
        intro b hb
        rw [hb]
        unfold Gate.HoldsRangeAt
        constructor
        · rintro ⟨_, _, _, hall⟩
          refine ⟨hle, by omega, fun k hk => ?_⟩
          rw [hlen] at hk
          by_cases hke : k < e.val
          · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
            simpa using (hall k (by simp; omega) (by simp; omega) (by simpa using hke)).symm
          · have : k = e.val := by omega
            subst this
            rw [List.getElem_append_right (by simp)]
            simp only [List.getElem_singleton]
            exact (hc.symm.trans h47).symm
        · rintro ⟨_, hl, hall⟩
          refine ⟨by simp, by scalar_tac, by simp; omega, fun k ht hp hk => ?_⟩
          have hke : k < e.val := by simpa using hk
          have := hall k (by omega)
          rw [List.getElem_append_left (by simp; omega), List.getElem_take] at this
          simpa using this.symm
      · rename_i h47
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, hl, hall⟩
        have := hall e.val (by omega)
        rw [List.getElem_append_right (by simp)] at this
        simp only [List.getElem_singleton] at this
        exact h47 (hc.trans this.symm)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨_, hl, _⟩
      rw [hlen] at hl
      scalar_tac

/-- 前から順に見て、初めて当たった所で `true` を返すループの仕様。 -/
private theorem any_spec {P : Bytes → Prop} (tracked : Slice TrackedPath)
    (body : Std.Usize → Result (ControlFlow Std.Usize Bool))
    (hbody : ∀ i : Std.Usize, (∀ j (h : j < tracked.val.length), j < i.val → ¬ P tracked.val[j].bytes.val) →
      body i ⦃ r => match r with
        | .done b => b = true ↔ ∃ p ∈ paths tracked, P p
        | .cont n => (∀ j (h : j < tracked.val.length), j < n.val → ¬ P tracked.val[j].bytes.val) ∧
            tracked.length - n.val < tracked.length - i.val ⦄) :
    loop body 0#usize ⦃ b => b = true ↔ ∃ p ∈ paths tracked, P p ⦄ := by
  apply loop.spec_decr_nat (fun (i : Std.Usize) => tracked.length - i.val)
    (fun (i : Std.Usize) => ∀ j (h : j < tracked.val.length), j < i.val → ¬ P tracked.val[j].bytes.val)
  · intro i hi
    apply WP.spec_mono (hbody i hi)
    intro r hr
    cases r <;> exact hr
  · intro j _ hj
    simp at hj

private theorem none_found {P : Bytes → Prop} {tracked : Slice TrackedPath} {n : Nat}
    (h : ∀ j (h : j < tracked.val.length), j < n → ¬ P tracked.val[j].bytes.val) (hn : tracked.val.length ≤ n) :
    ¬ ∃ p ∈ paths tracked, P p := by
  rintro ⟨p, hp, hP⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
  exact h j hj (by omega) hP

private theorem found {P : Bytes → Prop} {tracked : Slice TrackedPath} {i : Nat} (hi : i < tracked.val.length)
    (h : P tracked.val[i].bytes.val) : ∃ p ∈ paths tracked, P p :=
  ⟨_, List.mem_map_of_mem (List.getElem_mem hi), h⟩

private theorem next_none {P : Bytes → Prop} {tracked : Slice TrackedPath} {i n : Nat}
    (hpre : ∀ j (h : j < tracked.val.length), j < i → ¬ P tracked.val[j].bytes.val) (hi : i < tracked.val.length)
    (hne : ¬ P tracked.val[i].bytes.val) (hn : n = i + 1) :
    ∀ j (h : j < tracked.val.length), j < n → ¬ P tracked.val[j].bytes.val := by
  intro j hj hjn
  by_cases hji : j < i
  · exact hpre j hj hji
  · have : j = i := by omega
    subst this
    exact hne

@[step]
theorem has_same_named_directory_spec (p : TrackedPath) (tracked : Slice TrackedPath) :
    has_same_named_directory p tracked ⦃ b => b = true ↔ HasDirectory p.bytes.val (paths tracked) ⦄ := by
  unfold has_same_named_directory has_same_named_directory_loop
  apply any_spec (P := InDirectoryOf p.bytes.val)
  intro i hpre
  unfold has_same_named_directory_loop.body
  dsimp only
  split
  · have hi : i.val < tracked.val.length := by scalar_tac
    step as ⟨ t, ht ⟩
    step as ⟨ b, hb ⟩
    rw [ht] at hb
    split
    · simp only [WP.spec_ok, true_iff]
      exact found hi (hb.mp ‹_›)
    · step as ⟨ n, hn ⟩
      exact ⟨next_none hpre hi (mt hb.mpr ‹_›) hn, by scalar_tac⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact none_found hpre (by scalar_tac)

@[step]
theorem any_path_spec (r : SourceRoot) (tracked : Slice TrackedPath) :
    any_path r tracked ⦃ b => b = true ↔ ¬ MissingRoot r (paths tracked) ⦄ := by
  unfold any_path any_path_loop
  rw [MissingRoot, not_not]
  apply any_spec (P := Under r)
  intro i hpre
  unfold any_path_loop.body
  dsimp only
  split
  · have hi : i.val < tracked.val.length := by scalar_tac
    step as ⟨ t, ht ⟩
    step as ⟨ s, hs ⟩
    apply WP.spec_bind (holds_spec r s)
    intro b hb
    rw [hs, ht] at hb
    split
    · simp only [WP.spec_ok, true_iff]
      exact found hi (hb.mp ‹_›)
    · step as ⟨ n, hn ⟩
      exact ⟨next_none hpre hi (mt hb.mpr ‹_›) hn, by scalar_tac⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact none_found hpre (by scalar_tac)

@[step]
theorem any_source_spec (r : SourceRoot) (tracked : Slice TrackedPath) :
    any_source r tracked ⦃ b => b = true ↔ ¬ NoSource r (paths tracked) ⦄ := by
  unfold any_source any_source_loop
  rw [NoSource, not_not]
  apply any_spec (P := fun p => Under r p ∧ RustSource p)
  intro i hpre
  unfold any_source_loop.body
  dsimp only
  split
  · have hi : i.val < tracked.val.length := by scalar_tac
    step as ⟨ t, ht ⟩
    step as ⟨ s, hs ⟩
    apply WP.spec_bind (holds_spec r s)
    intro b hb
    rw [hs, ht] at hb
    split
    · step as ⟨ b1, hb1 ⟩
      rw [ht] at hb1
      split
      · simp only [WP.spec_ok, true_iff]
        exact found (P := fun p => Under r p ∧ RustSource p) hi ⟨hb.mp ‹_›, hb1.mp ‹_›⟩
      · step as ⟨ n, hn ⟩
        exact ⟨next_none (P := fun p => Under r p ∧ RustSource p) hpre hi (fun h => ‹¬ _› (hb1.mpr h.2)) hn,
          by scalar_tac⟩
    · step as ⟨ n, hn ⟩
      exact ⟨next_none (P := fun p => Under r p ∧ RustSource p) hpre hi (fun h => ‹¬ _› (hb.mpr h.1)) hn,
        by scalar_tac⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact none_found (P := fun p => Under r p ∧ RustSource p) hpre (by scalar_tac)

@[step]
theorem role_of_spec (p : TrackedPath) (tracked : Slice TrackedPath) :
    Role.of p tracked ⦃ r => RoleRule p.bytes.val (paths tracked) r ⦄ := by
  unfold Role.of
  step as ⟨ b, hb ⟩
  split
  · step as ⟨ b1, hb1 ⟩
    split
    · simp_all [RoleRule]
    · step as ⟨ b2, hb2 ⟩
      split
      · simp_all [RoleRule]
      · step as ⟨ b3, hb3 ⟩
        split <;> simp_all [RoleRule]
  · simp_all [RoleRule]

/-- 欠けの種類と、そのルートの実際の欠けの対応。 -/
def GapRule (all : List Bytes) : InventoryGap → Prop
  | .MissingRoot r => MissingRoot r all
  | .NoRustSource r => ¬ MissingRoot r all ∧ NoSource r all

@[step]
theorem under_spec (r : SourceRoot) (tracked : Slice TrackedPath) :
    InventoryGap.under r tracked ⦃ o => match o with
      | none => ¬ NoSource r (paths tracked)
      | some g => GapRule (paths tracked) g ⦄ := by
  unfold InventoryGap.under
  step as ⟨ b, hb ⟩
  split
  · step as ⟨ b1, hb1 ⟩
    split <;> simp_all [GapRule]
  · simp_all [GapRule]

@[step]
theorem first_spec (tracked : Slice TrackedPath) :
    InventoryGap.first tracked ⦃ o => match o with
      | none => ∀ r, ¬ NoSource r (paths tracked)
      | some g => GapRule (paths tracked) g ⦄ := by
  unfold InventoryGap.first
  step as ⟨ o, ho ⟩
  cases o with
  | some g => simpa [WP.spec_ok] using ho
  | none =>
    dsimp only
    step as ⟨ o1, ho1 ⟩
    cases o1 with
    | some g => simpa [WP.spec_ok] using ho1
    | none =>
      dsimp only
      apply WP.spec_mono (under_spec _ _)
      intro o2 ho2
      cases o2 with
      | some g => exact ho2
      | none =>
        intro r
        cases r
        · exact ho
        · exact ho1
        · exact ho2

theorem classify_loop_spec (tracked : Slice TrackedPath) :
    classify_loop tracked (alloc.vec.Vec.new Role) 0#usize ⦃ roles =>
      roles.val.length = tracked.val.length ∧
      ∀ i (h : i < tracked.val.length) (h' : i < roles.val.length),
        RoleRule tracked.val[i].bytes.val (paths tracked) roles.val[i] ⦄ := by
  unfold classify_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec Role × Std.Usize) => tracked.length - s.2.val)
    (fun (s : alloc.vec.Vec Role × Std.Usize) => s.1.val.length = s.2.val ∧ s.2.val ≤ tracked.val.length ∧
      ∀ i (h : i < tracked.val.length) (h' : i < s.1.val.length),
        RoleRule tracked.val[i].bytes.val (paths tracked) s.1.val[i])
  · rintro ⟨roles, i⟩ ⟨hlen, hle, hpre⟩
    dsimp only at hlen hle hpre ⊢
    unfold classify_loop.body
    dsimp only
    split
    · have hi : i.val < tracked.val.length := by scalar_tac
      step as ⟨ t, ht ⟩
      step as ⟨ r, hr ⟩
      rw [ht] at hr
      apply WP.spec_bind (alloc.vec.Vec.push_spec roles r (by scalar_tac))
      intro pushed hpushed
      step as ⟨ n, hn ⟩
      refine ⟨by rw [hpushed]; simp; omega, by omega, ?_, by scalar_tac⟩
      intro j hj hj'
      simp only [hpushed]
      by_cases hji : j < roles.val.length
      · rw [List.getElem_append_left hji]
        exact hpre j hj hji
      · have : j = i.val := by
          simp only [hpushed, List.length_append, List.length_cons, List.length_nil] at hj'
          omega
        subst this
        rw [List.getElem_append_right (by omega)]
        simpa using hr
    · simp only [WP.spec_ok]
      exact ⟨by scalar_tac, hpre⟩
  · simp

/-- 分類の全体。どのパスの並びでも panic せず、欠けがあればその欠けを、無ければパスと同じ数の役割を返す。 -/
theorem classify_spec (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => match result with
      | .Ok roles => (∀ r, ¬ NoSource r (paths tracked)) ∧ roles.val.length = tracked.val.length ∧
          ∀ p r, Assigns tracked result p r → RoleRule p (paths tracked) r
      | .Err g => GapRule (paths tracked) g ⦄ := by
  unfold classify
  step as ⟨ o, ho ⟩
  cases o with
  | some g => simpa [WP.spec_ok] using ho
  | none =>
    dsimp only
    apply WP.spec_bind (classify_loop_spec tracked)
    rintro roles ⟨hlen, hall⟩
    simp only [WP.spec_ok]
    refine ⟨ho, hlen, ?_⟩
    rintro p r ⟨roles', i, heq, hp, hr⟩
    cases heq
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hr
    simpa [paths] using hall i (by simpa [paths] using hi) hi'

/-- 付いた役割は、必ず規則に合う。 -/
theorem assigned_spec (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r → RoleRule p (paths tracked) r ⦄ := by
  apply WP.spec_mono (classify_spec tracked)
  intro result h p r ha
  cases result with
  | Ok roles => exact h.2.2 p r ha
  | Err g =>
    obtain ⟨_, _, heq, _⟩ := ha
    cases heq

/-! ## Quint の不変条件に対応する定理 -/

/-- どのパスも、ちょうど1つの役割の規則に合う（排他で網羅）。 -/
theorem exactlyOneRule (p : Bytes) (all : List Bytes) : ∃! r, RoleRule p all r := by
  by_cases h1 : RustSource p
  · by_cases h2 : EntryPath p
    · exact ⟨.Entry, ⟨h1, h2⟩, fun r hr => by cases r <;> simp_all [RoleRule]⟩
    · by_cases h3 : TestPath p
      · exact ⟨.UnitTest, ⟨h1, h2, h3⟩, fun r hr => by cases r <;> simp_all [RoleRule]⟩
      · by_cases h4 : HasDirectory p all
        · exact ⟨.Parent, ⟨h1, h2, h3, h4⟩, fun r hr => by cases r <;> simp_all [RoleRule]⟩
        · exact ⟨.Leaf, ⟨h1, h2, h3, h4⟩, fun r hr => by cases r <;> simp_all [RoleRule]⟩
  · exact ⟨.Outside, h1, fun r hr => by cases r <;> simp_all [RoleRule]⟩

/-- 欠けが無ければ、追跡しているどのパスにも、ちょうど1つの役割が付く。同じパスが2度あっても役割は同じ。

Quint: `everyPathHasOneRole` -/
theorem everyPathHasOneRole (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ roles, result = .Ok roles →
      ∀ p ∈ paths tracked, ∃! r, Assigns tracked result p r ⦄ := by
  apply WP.spec_mono (classify_spec tracked)
  rintro result h roles rfl p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have hi' : i < roles.val.length := by rw [h.2.1]; simpa [paths] using hi
  refine ⟨roles.val[i], ⟨roles, i, rfl, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'⟩, ?_⟩
  intro r hr
  exact (exactlyOneRule _ (paths tracked)).unique (h.2.2 _ _ hr)
    (h.2.2 _ _ ⟨roles, i, rfl, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'⟩)

/-- 対象外になるのは、3つのルートの `src` の下の `.rs` でないときだけ。

Quint: `outsideIffNotRustUnderSrc` -/
theorem outsideIffNotRustUnderSrc (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r → (r ≠ .Outside ↔ RustSource p) ⦄ := by
  apply WP.spec_mono (assigned_spec tracked)
  intro result h p r ha
  have := h p r ha
  cases r <;> simp_all [RoleRule]

/-- 入口は、`src` の直下の `lib.rs` と `main.rs` だけ。

Quint: `entryIffDirectlyUnderSrc` -/
theorem entryIffDirectlyUnderSrc (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r →
      (r = .Entry ↔ RustSource p ∧ EntryPath p) ⦄ := by
  apply WP.spec_mono (assigned_spec tracked)
  intro result h p r ha
  have := h p r ha
  cases r <;> simp_all [RoleRule]

/-- 2つの綴りが同じパスの末尾に来るなら、短い方は長い方の末尾にある。 -/
private theorem suffixes_agree {s t p : Bytes} (hs : s <:+ p) (ht : t <:+ p) (h : s.length ≤ t.length) : s <:+ t :=
  List.suffix_of_suffix_length_le hs ht h

/-- `_test.rs` で終わる名前は、入口にならない。 -/
theorem test_is_not_entry {p : Bytes} (h : TestPath p) : ¬ EntryPath p := by
  rintro (he | he)
  · exact absurd (suffixes_agree h he (by decide)) (by decide)
  · exact absurd (suffixes_agree h he (by decide)) (by decide)

/-- 単体テストは、`src` の下で `_test.rs` で終わるものだけ。

Quint: `unitTestIffTestSuffix` -/
theorem unitTestIffTestSuffix (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r →
      (r = .UnitTest ↔ RustSource p ∧ TestPath p) ⦄ := by
  apply WP.spec_mono (assigned_spec tracked)
  intro result h p r ha
  have := h p r ha
  have hne := @test_is_not_entry p
  cases r <;> simp_all [RoleRule]

/-- 親は、入口でも単体テストでもなく、同じ名前のディレクトリに追跡しているパスがあるものだけ。

Quint: `parentIffSameNamedDirectory` -/
theorem parentIffSameNamedDirectory (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r →
      (r = .Parent ↔ RustSource p ∧ ¬ EntryPath p ∧ ¬ TestPath p ∧
        ∃ other ∈ paths tracked, InDirectoryOf p other) ⦄ := by
  apply WP.spec_mono (assigned_spec tracked)
  intro result h p r ha
  have := h p r ha
  cases r <;> simp_all [RoleRule, HasDirectory]

def modName : Bytes := [47#u8, 109#u8, 111#u8, 100#u8, 46#u8, 114#u8, 115#u8] -- /mod.rs

def testsSuffix : Bytes := [116#u8, 101#u8, 115#u8, 116#u8, 115#u8, 46#u8, 114#u8, 115#u8] -- tests.rs

/-- `mod.rs` と、`tests.rs`、`*_tests.rs` も、`src` の下にあれば末端か親になる。

Quint: `testsAndModAreNotExcluded` -/
theorem testsAndModAreNotExcluded (tracked : Slice TrackedPath) :
    classify tracked ⦃ result => ∀ p r, Assigns tracked result p r → RustSource p →
      modName <:+ p ∨ testsSuffix <:+ p → r = .Leaf ∨ r = .Parent ⦄ := by
  apply WP.spec_mono (assigned_spec tracked)
  intro result h p r ha hsrc hname
  have hrule := h p r ha
  have hentry : ¬ EntryPath p := by
    rintro (he | he) <;> rcases hname with hn | hn <;>
      exact absurd (suffixes_agree hn he (by decide)) (by decide)
  have htest : ¬ TestPath p := by
    intro ht
    rcases hname with hn | hn <;> exact absurd (suffixes_agree hn ht (by decide)) (by decide)
  cases r <;> simp_all [RoleRule]

/-- `src` より上にどのディレクトリがいくつあっても、役割は変わらない。同じ名前のディレクトリの有無は、
両方でそろっているとする。

Quint: `depthDoesNotMatter` -/
theorem depthDoesNotMatter {above above' below : Bytes} {all all' : List Bytes} {r r' : Role}
    (h : Under .Crates (above ++ srcSegment ++ below) ∨ Under .Tools (above ++ srcSegment ++ below) ∨
      Under .Xtask (above ++ srcSegment ++ below))
    (h' : Under .Crates (above' ++ srcSegment ++ below) ∨ Under .Tools (above' ++ srcSegment ++ below) ∨
      Under .Xtask (above' ++ srcSegment ++ below))
    (hdir : HasDirectory (above ++ srcSegment ++ below) all ↔ HasDirectory (above' ++ srcSegment ++ below) all')
    (hr : RoleRule (above ++ srcSegment ++ below) all r)
    (hr' : RoleRule (above' ++ srcSegment ++ below) all' r') : r = r' := by
  have hsource : RustSource (above ++ srcSegment ++ below) ↔ RustSource (above' ++ srcSegment ++ below) := by
    unfold RustSource
    rw [suffix_after_src (by decide), suffix_after_src (pre := above') (by decide)]
    exact ⟨fun k => ⟨h', k.2.1, ⟨above', below, rfl⟩⟩, fun k => ⟨h, k.2.1, ⟨above, below, rfl⟩⟩⟩
  have hentry : EntryPath (above ++ srcSegment ++ below) ↔ EntryPath (above' ++ srcSegment ++ below) := by
    unfold EntryPath
    rw [suffix_after_src (by decide), suffix_after_src (s := mainEntry) (by decide),
      suffix_after_src (pre := above') (by decide), suffix_after_src (s := mainEntry) (pre := above') (by decide)]
  have htest : TestPath (above ++ srcSegment ++ below) ↔ TestPath (above' ++ srcSegment ++ below) := by
    unfold TestPath
    rw [suffix_after_src (by decide), suffix_after_src (pre := above') (by decide)]
  have hsame : RoleRule (above' ++ srcSegment ++ below) all' r := by
    cases r <;> simp only [RoleRule] at hr ⊢ <;> simpa only [← hsource, ← hentry, ← htest, ← hdir] using hr
  exact (exactlyOneRule _ all').unique hsame hr'

/-- `src` の下の `.rs` が無いルートがあれば、役割の一覧を返さない。空の一覧として通ることはない。

Quint: `gapIsNeverAnEmptyResult` -/
theorem gapIsNeverAnEmptyResult (tracked : Slice TrackedPath) (r : SourceRoot) (h : NoSource r (paths tracked)) :
    classify tracked ⦃ result => ∃ g, result = .Err g ⦄ := by
  apply WP.spec_mono (classify_spec tracked)
  intro result hresult
  cases result with
  | Ok roles => exact absurd h (hresult.1 r)
  | Err g => exact ⟨g, rfl⟩

/-- 名指したルートには、その欠けがある。

Quint: `gapNamesTheFault` -/
theorem gapNamesTheFault (tracked : Slice TrackedPath) :
    classify tracked ⦃ result =>
      (∀ r, result = .Err (.MissingRoot r) → MissingRoot r (paths tracked)) ∧
      (∀ r, result = .Err (.NoRustSource r) → ¬ MissingRoot r (paths tracked) ∧ NoSource r (paths tracked)) ⦄ := by
  apply WP.spec_mono (classify_spec tracked)
  intro result h
  constructor <;> rintro r rfl <;> exact h

/-- どのルートにも `src` の下の `.rs` があれば、追跡しているパスと同じ数の役割を返す。

Quint: `completeRootsAreClassified` -/
theorem completeRootsAreClassified (tracked : Slice TrackedPath) (h : ∀ r, ¬ NoSource r (paths tracked)) :
    classify tracked ⦃ result => ∃ roles, result = .Ok roles ∧ roles.val.length = tracked.val.length ⦄ := by
  apply WP.spec_mono (classify_spec tracked)
  intro result hresult
  cases result with
  | Ok roles => exact ⟨roles, rfl, hresult.2.1⟩
  | Err g =>
    cases g with
    | MissingRoot r => exact absurd (fun ⟨p, hp, hu, _⟩ => hresult ⟨p, hp, hu⟩) (h r)
    | NoRustSource r => exact absurd hresult.2 (h r)

/-! ## 前提が成り立つ例

前提を置く定理と、`Assigns` についての定理が、成り立たない前提の上にないことを示す。
-/

def cratesLib : Bytes := rootDir .Crates ++ [97#u8] ++ libEntry -- crates/a/src/lib.rs

def toolsLib : Bytes := rootDir .Tools ++ [97#u8] ++ libEntry -- tools/a/src/lib.rs

def xtaskMain : Bytes := [120#u8, 116#u8, 97#u8, 115#u8, 107#u8] ++ mainEntry -- xtask/src/main.rs

/-- crates/a/src/ -/
def shallow : Bytes := rootDir .Crates ++ [97#u8] ++ srcSegment

/-- crates/b/a/src/ -/
def deep : Bytes := rootDir .Crates ++ [98#u8, 47#u8, 97#u8] ++ srcSegment

def foo : Bytes := [102#u8, 111#u8, 111#u8] -- foo

def child : Bytes := [47#u8, 97#u8, 46#u8, 114#u8, 115#u8] -- /a.rs

def bar : Bytes := [98#u8, 97#u8, 114#u8] -- bar

/-- 1階層と2階層のパッケージに、親と子、単体テスト、対象外のパスを置いた一覧。 -/
def sample : List Bytes := [cratesLib, toolsLib, xtaskMain, shallow ++ foo ++ rsSuffix, shallow ++ foo ++ child,
  deep ++ foo ++ rsSuffix, deep ++ foo ++ child, shallow ++ foo ++ testSuffix, toolsLib.take 7]

/-- 5つの役割のどれにも、規則に合うパスがある。 -/
theorem every_role_occurs :
    RoleRule cratesLib sample .Entry ∧ RoleRule (shallow ++ foo ++ testSuffix) sample .UnitTest ∧
    RoleRule (shallow ++ foo ++ rsSuffix) sample .Parent ∧ RoleRule (shallow ++ foo ++ child) sample .Leaf ∧
    RoleRule (toolsLib.take 7) sample .Outside := by
  simp only [RoleRule]
  decide

/-- `foo.rs` の隣の `foobar/a.rs` は、`foo.rs` を親にしない。 -/
theorem similar_directory_keeps_a_leaf :
    RoleRule (shallow ++ foo ++ rsSuffix) [shallow ++ foo ++ rsSuffix, shallow ++ foo ++ bar ++ child] .Leaf := by
  simp only [RoleRule]
  decide

/-- `completeRootsAreClassified` の前提が成り立つ例。 -/
theorem complete_roots_satisfiable : ∀ r, ¬ NoSource r sample := by
  intro r
  cases r <;> decide

/-- `gapIsNeverAnEmptyResult` の前提と、`gapNamesTheFault` の2つの欠けが成り立つ例。 -/
theorem gaps_satisfiable :
    MissingRoot .Xtask [cratesLib, toolsLib] ∧ NoSource .Xtask [cratesLib, toolsLib] ∧
    ¬ MissingRoot .Tools [cratesLib, toolsLib.take 7] ∧ NoSource .Tools [cratesLib, toolsLib.take 7] := by
  decide

/-- `depthDoesNotMatter` の前提が、1階層と2階層の `foo.rs` で成り立つ例。どちらも親になる。 -/
theorem depth_premises_satisfiable :
    Under .Crates (shallow ++ foo ++ rsSuffix) ∧ Under .Crates (deep ++ foo ++ rsSuffix) ∧
    (HasDirectory (shallow ++ foo ++ rsSuffix) sample ↔ HasDirectory (deep ++ foo ++ rsSuffix) sample) ∧
    RoleRule (shallow ++ foo ++ rsSuffix) sample .Parent ∧ RoleRule (deep ++ foo ++ rsSuffix) sample .Parent := by
  simp only [RoleRule]
  decide

/-- `testsAndModAreNotExcluded` の前提が成り立つ例（`src` の直下の `mod.rs` と `tests.rs`）。 -/
theorem ordinary_names_satisfiable :
    (RustSource (rootDir .Crates ++ [97#u8, 47#u8, 115#u8, 114#u8, 99#u8] ++ modName) ∧
      modName <:+ rootDir .Crates ++ [97#u8, 47#u8, 115#u8, 114#u8, 99#u8] ++ modName) ∧
    RustSource (shallow ++ testsSuffix) ∧ testsSuffix <:+ shallow ++ testsSuffix := by
  decide

private theorem fits {α : Type} {l : List α} (h : l.length ≤ 100) : l.length ≤ Std.Usize.max := by
  scalar_tac

/-- 短いパスの短い一覧は、分類の入力にできる。 -/
private theorem is_an_input {all : List Bytes} (hlen : all.length ≤ 100) (h : ∀ p ∈ all, p.length ≤ 100) :
    ∃ tracked : Slice TrackedPath, paths tracked = all := by
  refine ⟨Slice.from (all.attach.map fun p => ⟨alloc.vec.Vec.from p.1 (fits (h p.1 p.2))⟩)
    (fits (by rwa [List.length_map, List.length_attach])), ?_⟩
  simp [paths, Function.comp_def]

/-- `sample` を分類の入力にできる。`paths tracked` を使う定理に、実際の入力がある。 -/
theorem sample_is_an_input : ∃ tracked : Slice TrackedPath, paths tracked = sample :=
  is_an_input (by decide) (by decide)

/-- 実際の一覧に分類を当てると、`Assigns` が成り立つパスがある。入力があることは `sample_is_an_input` が示す。 -/
theorem assigned_occurs (tracked : Slice TrackedPath) (h : paths tracked = sample) :
    classify tracked ⦃ result => Assigns tracked result (shallow ++ foo ++ rsSuffix) .Parent ⦄ := by
  apply WP.spec_mono (WP.spec_and (everyPathHasOneRole tracked) (WP.spec_and (assigned_spec tracked)
    (completeRootsAreClassified tracked (h ▸ complete_roots_satisfiable))))
  rintro result ⟨hone, hrule, roles, hok, _⟩
  obtain ⟨r, hr, _⟩ := hone roles hok _ (h ▸ (by decide : shallow ++ foo ++ rsSuffix ∈ sample))
  have hparent : RoleRule (shallow ++ foo ++ rsSuffix) (paths tracked) .Parent := h ▸ every_role_occurs.2.2.1
  exact (exactlyOneRule _ _).unique (hrule _ _ hr) hparent ▸ hr

/-- 仕様が成り立つ計算は `ok` を返し、その結果が仕様を満たす。 -/
private theorem returns {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) : ∃ value, m = ok value ∧ p value := by
  cases m <;> simp_all

/-- `mod`、`tests`、`ignored_tests`。 -/
def ordinaryStems : List Bytes := [[109#u8, 111#u8, 100#u8], [116#u8, 101#u8, 115#u8, 116#u8, 115#u8],
  [105#u8, 103#u8, 110#u8, 111#u8, 114#u8, 101#u8, 100#u8, 95#u8, 116#u8, 101#u8, 115#u8, 116#u8, 115#u8]]

/-- 3つのルートがそろい、`shallow` には通常名のファイルだけを、`deep` には同じ名前のディレクトリの子も置いた一覧。 -/
def ordinarySample : List Bytes := [cratesLib, toolsLib, xtaskMain] ++ ordinaryStems.flatMap fun stem =>
  [shallow ++ stem ++ rsSuffix, deep ++ stem ++ rsSuffix, deep ++ stem ++ child]

/-- `testsAndModAreNotExcluded` の前提が、1つの入力の同じパスでそろう例。分類は `ok` を返し、`mod.rs`、`tests.rs`、
`ignored_tests.rs` のどれも、`shallow` では末端、同じ名前のディレクトリがある `deep` では親になる。 -/
theorem ordinary_names_are_assigned : ∃ (tracked : Slice TrackedPath) (roles : alloc.vec.Vec Role),
    paths tracked = ordinarySample ∧ classify tracked = ok (.Ok roles) ∧
    ∀ stem ∈ ordinaryStems, ∀ c ∈ [(shallow, Role.Leaf), (deep, Role.Parent)],
      Assigns tracked (.Ok roles) (c.1 ++ stem ++ rsSuffix) c.2 ∧
      RoleRule (c.1 ++ stem ++ rsSuffix) (paths tracked) c.2 ∧ RustSource (c.1 ++ stem ++ rsSuffix) ∧
      (modName <:+ c.1 ++ stem ++ rsSuffix ∨ testsSuffix <:+ c.1 ++ stem ++ rsSuffix) := by
  obtain ⟨tracked, h⟩ := is_an_input (all := ordinarySample) (by decide) (by decide)
  obtain ⟨_, hok, hone, hrule, roles, rfl, _⟩ := returns (WP.spec_and (everyPathHasOneRole tracked)
    (WP.spec_and (assigned_spec tracked) (completeRootsAreClassified tracked (h ▸ by intro r; cases r <;> decide))))
  refine ⟨tracked, roles, h, hok, fun stem hstem c hc => ?_⟩
  have premises : ∀ stem ∈ ordinaryStems, ∀ c ∈ [(shallow, Role.Leaf), (deep, Role.Parent)],
      c.1 ++ stem ++ rsSuffix ∈ ordinarySample ∧ RoleRule (c.1 ++ stem ++ rsSuffix) ordinarySample c.2 ∧
      RustSource (c.1 ++ stem ++ rsSuffix) ∧
      (modName <:+ c.1 ++ stem ++ rsSuffix ∨ testsSuffix <:+ c.1 ++ stem ++ rsSuffix) := by decide
  obtain ⟨hmem, hwant, hname⟩ := premises stem hstem c hc
  rw [← h] at hmem hwant
  obtain ⟨r, hr, _⟩ := hone roles rfl _ hmem
  exact ⟨(exactlyOneRule _ _).unique (hrule _ _ hr) hwant ▸ hr, hwant, hname⟩

/-- `tools` だけにパスが無い入力では、前提の欠けが成り立ち、分類は実際にその欠けを返す。 -/
theorem missing_root_is_returned : ∃ tracked : Slice TrackedPath, paths tracked = [cratesLib, xtaskMain] ∧
    ¬ NoSource .Crates (paths tracked) ∧ ¬ NoSource .Xtask (paths tracked) ∧ NoSource .Tools (paths tracked) ∧
    MissingRoot .Tools (paths tracked) ∧ classify tracked = ok (.Err (.MissingRoot .Tools)) := by
  obtain ⟨tracked, h⟩ := is_an_input (all := [cratesLib, xtaskMain]) (by decide) (by decide)
  obtain ⟨result, hok, hgap⟩ := returns (classify_spec tracked)
  refine ⟨tracked, h, by rw [h]; decide, by rw [h]; decide, by rw [h]; decide, by rw [h]; decide, ?_⟩
  rw [hok]
  rw [h] at hgap
  rcases result with roles | ⟨r⟩ | ⟨r⟩
  · exact absurd (by decide) (hgap.1 .Tools)
  all_goals cases r <;> first | rfl | exact absurd (show GapRule _ _ from hgap) (by unfold GapRule; decide)

/-- `tools` だけに、パスはあっても `src` の下の `.rs` が無い入力では、前提の欠けが成り立ち、分類は実際にその欠けを返す。 -/
theorem sourceless_root_is_returned : ∃ tracked : Slice TrackedPath,
    paths tracked = [cratesLib, xtaskMain, toolsLib.take 7] ∧
    ¬ NoSource .Crates (paths tracked) ∧ ¬ NoSource .Xtask (paths tracked) ∧ NoSource .Tools (paths tracked) ∧
    ¬ MissingRoot .Tools (paths tracked) ∧ classify tracked = ok (.Err (.NoRustSource .Tools)) := by
  obtain ⟨tracked, h⟩ := is_an_input (all := [cratesLib, xtaskMain, toolsLib.take 7]) (by decide) (by decide)
  obtain ⟨result, hok, hgap⟩ := returns (classify_spec tracked)
  refine ⟨tracked, h, by rw [h]; decide, by rw [h]; decide, by rw [h]; decide, by rw [h]; decide, ?_⟩
  rw [hok]
  rw [h] at hgap
  rcases result with roles | ⟨r⟩ | ⟨r⟩
  · exact absurd (by decide) (hgap.1 .Tools)
  all_goals cases r <;> first | rfl | exact absurd (show GapRule _ _ from hgap) (by unfold GapRule; decide)

end fraktory_tool_decision.PackageCohesion
