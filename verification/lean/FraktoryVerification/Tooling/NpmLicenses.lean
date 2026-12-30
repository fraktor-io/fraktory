import FraktoryVerification.Tooling.MutateModel
open Aeneas Aeneas.Std Result

namespace fraktory_tool_decision.NpmLicenses

open license_checks.license_check license_checks.definition license_checks.file_mode license_checks.tree_entry mutate_model.changes.relevant

/-- 共通の許可と開発用の追加許可を、1 件の要求に適用する条件。 -/
theorem permits_iff (common extra dev : Bool) :
    license_checks.license_check.permits common extra dev ⦃ b =>
      b = true ↔ common = true ∨ (dev = true ∧ extra = true) ⦄ := by
  cases common <;> cases extra <;> cases dev <;> simp [license_checks.license_check.permits]

@[step]
theorem named_spec (paths : Slice Std.U8) (s e : Std.Usize) (file : Slice Std.U8) (root : Bool) :
    named paths s e file root ⦃ _ => True ⦄ := by
  unfold named
  step*

theorem relevant_spec (c : LicenseCheck) (paths : Slice Std.U8) (s e : Std.Usize) :
    c.relevant paths s e ⦃ b => b = true ↔ c.relevant paths s e = ok true ⦄ := by
  have h : c.relevant paths s e ⦃ _ => True ⦄ := by
    unfold LicenseCheck.relevant
    cases c <;> step*
  generalize c.relevant paths s e = r at *
  cases r <;> simp_all [Result.ok.injEq]

/-- git diff -z のパスは先頭または NUL の直後から、次の NUL または末尾まで。 -/
def Starts (text : List Std.U8) (s : Nat) : Prop :=
  s < text.length ∧ (s = 0 ∨ ∃ h : s - 1 < text.length, 0 < s ∧ text[s - 1] = 0#u8)

def Ends (text : List Std.U8) (start stop : Nat) : Prop :=
  start ≤ stop ∧ stop ≤ text.length ∧
  (∀ j (hj : j < text.length), start ≤ j → j < stop → text[j] ≠ 0#u8) ∧
  (∀ h : stop < text.length, text[stop] = 0#u8)

theorem Ends.unique {text : List Std.U8} {start e1 e2 : Nat}
    (h1 : Ends text start e1) (h2 : Ends text start e2) : e1 = e2 := by
  by_cases hlt : e1 < e2
  · have he1 : e1 < text.length := Nat.lt_of_lt_of_le hlt h2.2.1
    exact False.elim (h2.2.2.1 e1 he1 h1.1 hlt (h1.2.2.2 he1))
  · by_cases hgt : e2 < e1
    · have he2 : e2 < text.length := Nat.lt_of_lt_of_le hgt h1.2.1
      exact False.elim (h1.2.2.1 e2 he2 h2.1 hgt (h2.2.2.2 he2))
    · exact Nat.le_antisymm (Nat.le_of_not_lt hgt) (Nat.le_of_not_lt hlt)

theorem path_end_loop_exact_spec (text : Slice Std.U8) (start index : Std.Usize)
    (h1 : start.val ≤ index.val) (h2 : index.val ≤ text.length)
    (hpre : ∀ j (hj : j < text.length), start.val ≤ j → j < index.val → text.val[j] ≠ 0#u8) :
    path_end_loop text index ⦃ e => Ends text.val start.val e.val ⦄ := by
  unfold path_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => text.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ i.val ≤ text.length ∧
      ∀ j (hj : j < text.length), start.val ≤ j → j < i.val → text.val[j] ≠ 0#u8)
  · rintro i ⟨hi1, hi2, hipre⟩
    unfold path_end_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ b, hb ⟩
      split
      · rename_i hnl
        simp only [WP.spec_ok]
        refine ⟨hi1, hi2, hipre, ?_⟩
        intro _
        rw [← hb]
        exact hnl
      · rename_i hnnl
        step as ⟨ i1, hi1' ⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j hj hsj hji
        by_cases hjlt : j < i.val
        · exact hipre j hj hsj hjlt
        · have hjeq : j = i.val := by scalar_tac
          subst hjeq
          rw [← hb]
          exact hnnl
    · rename_i hge
      simp only [WP.spec_ok]
      have hlen_eq : i.val = text.length := by scalar_tac
      refine ⟨by scalar_tac, Nat.le_refl _, ?_, ?_⟩
      · intro j hj hsj hjlen
        exact hipre j hj hsj (by scalar_tac)
      · intro hlt
        exact False.elim (Nat.lt_irrefl _ hlt)
  · exact ⟨h1, h2, hpre⟩

theorem path_end_exact_spec (text : Slice Std.U8) (start : Std.Usize) (h : start.val ≤ text.length) :
    path_end text start ⦃ e => Ends text.val start.val e.val ⦄ :=
  path_end_loop_exact_spec text start start (Nat.le_refl _) h
    (fun _ _ h1 h2 => False.elim (Nat.not_lt_of_ge h1 h2))

/-- 検査対象のパスが一つでもある。範囲の定義は走査の実装に依存しない。 -/
def HasRelevant (c : LicenseCheck) (paths : Slice Std.U8) : Prop :=
  ∃ s e : Std.Usize, Starts paths.val s.val ∧ Ends paths.val s.val e.val ∧
    c.relevant paths s e = ok true

private theorem after_path {text : List Std.U8} {i e s : Nat}
    (he : Ends text i e) (hs : Starts text s) (hi : i < s) : e < s := by
  rcases hs.2 with h | ⟨hp, _, hzero⟩
  · omega
  · by_contra hnot
    exact he.2.2.1 (s - 1) hp (by omega) (by omega) hzero

theorem required_iff (c : LicenseCheck) (paths : Slice Std.U8) :
    c.required paths ⦃ b => b = true ↔ HasRelevant c paths ⦄ := by
  unfold LicenseCheck.required LicenseCheck.required_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => paths.length - i.val)
    (fun (i : Std.Usize) =>
      (i.val < paths.length → Starts paths.val i.val) ∧
      ∀ s e : Std.Usize, Starts paths.val s.val → Ends paths.val s.val e.val →
        s.val < i.val → c.relevant paths s e ≠ ok true)
  · rintro i ⟨hstart, hpre⟩
    unfold LicenseCheck.required_loop.body
    dsimp only
    split
    · have hi : i.val < paths.length := by scalar_tac
      apply WP.spec_bind (path_end_exact_spec paths i (Nat.le_of_lt hi))
      intro e he
      apply WP.spec_bind (relevant_spec c paths i e)
      intro b hb
      split
      · rename_i ht
        simp only [WP.spec_ok, true_iff]
        exact ⟨i, e, hstart hi, he, hb.mp ht⟩
      · rename_i hf
        have earlier : ∀ s t : Std.Usize, Starts paths.val s.val → Ends paths.val s.val t.val →
            s.val ≤ e.val → c.relevant paths s t ≠ ok true := by
          intro s t hs hst hle
          rcases Nat.lt_trichotomy s.val i.val with h | h | h
          · exact hpre s t hs hst h
          · have eq : s = i := by scalar_tac
            subst s
            have et := Ends.unique hst he
            have eq : t = e := by scalar_tac
            subst t
            exact fun hmatch => hf (hb.mpr hmatch)
          · exact False.elim (Nat.not_lt_of_ge hle (after_path he hs h))
        split
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
          rintro ⟨s, t, hs, hst, hm⟩
          exact earlier s t hs hst (Nat.le_trans (Nat.le_of_lt hs.1) (by scalar_tac)) hm
        · have hlt : e.val < paths.length := by scalar_tac
          step as ⟨next, hn⟩
          refine ⟨?_, ?_, ?_⟩
          · intro h
            exact ⟨h, Or.inr (by rw [hn]; exact ⟨hlt, Nat.succ_pos _, he.2.2.2 hlt⟩)⟩
          · intro s t hs hst h
            exact earlier s t hs hst (by scalar_tac)
          · exact Nat.sub_lt_sub_left hi (Nat.lt_of_le_of_lt he.1 (hn ▸ Nat.lt_succ_self _))
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨s, t, hs, hst, hm⟩
      exact hpre s t hs hst (Nat.lt_of_lt_of_le hs.1 (by scalar_tac)) hm
  · exact ⟨fun h => ⟨h, Or.inl rfl⟩, fun _ _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

/-- git のモードの 6 バイト（ASCII）。Rust の定数を参照せずに書く。 -/
def RegularBytes : List Std.U8 := [49#u8, 48#u8, 48#u8, 54#u8, 52#u8, 52#u8]
def ExecutableBytes : List Std.U8 := [49#u8, 48#u8, 48#u8, 55#u8, 53#u8, 53#u8]
def SubmoduleBytes : List Std.U8 := [49#u8, 54#u8, 48#u8, 48#u8, 48#u8, 48#u8]

private theorem holds_whole {text pattern : List Std.U8} (h : text.length = pattern.length) :
    Gate.HoldsAt text 0 pattern ↔ text = pattern := by
  unfold Gate.HoldsAt Gate.HoldsRangeAt
  constructor
  · rintro ⟨_, _, _, hall⟩
    apply List.ext_getElem h
    intro i h1 h2
    simpa using hall i (by simpa using h1) (by simpa using h2) (by simpa using h2)
  · rintro rfl
    simp

private theorem literal_spec {n : Std.Usize} (a : Array Std.U8 n) :
    lift (Array.to_slice a) ⦃ s => s.val = a.val ⦄ := by
  simp [lift, WP.spec_ok, Array.to_slice]

private theorem holds_mode (mode pattern : Slice Std.U8) (bytes : List Std.U8)
    (hp : pattern.val = bytes) (h : mode.val.length = bytes.length) :
    gate.bytes.holds_at mode 0#usize pattern ⦃ b => b = true ↔ mode.val = bytes ⦄ := by
  subst hp
  apply WP.spec_mono (Gate.holds_at_exact_spec mode 0#usize pattern)
  intro b hb
  exact hb.trans (holds_whole h)

/-- 通常のファイルとサブモジュールになるのは、モードがちょうど一致するときだけ。ほかはすべて Irregular になる。 -/
theorem file_mode_spec (mode : Slice Std.U8) :
    FileMode.of mode ⦃ m =>
      (m = FileMode.Regular ↔ mode.val = RegularBytes ∨ mode.val = ExecutableBytes) ∧
      (m = FileMode.Submodule ↔ mode.val = SubmoduleBytes) ⦄ := by
  unfold FileMode.of
  dsimp only
  split
  · rename_i hne
    have hlen : mode.val.length ≠ 6 := by
      intro h
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne (by scalar_tac)
    have hother (bytes : List Std.U8) (h : bytes.length = 6) : mode.val ≠ bytes :=
      fun heq => hlen (heq ▸ h)
    simp [WP.spec_ok, hother RegularBytes rfl, hother ExecutableBytes rfl, hother SubmoduleBytes rfl]
  · rename_i heq
    have hlen : mode.val.length = 6 := by
      simp only [bne_iff_ne, ne_eq, not_not] at heq
      scalar_tac
    apply WP.spec_bind (literal_spec _)
    intro s hs
    apply WP.spec_bind (holds_mode mode s RegularBytes hs hlen)
    intro b hb
    split
    · have h := hb.mp ‹_›
      simp [WP.spec_ok, h, RegularBytes, SubmoduleBytes]
    · have h1 := mt hb.mpr ‹_›
      apply WP.spec_bind (literal_spec _)
      intro s hs
      apply WP.spec_bind (holds_mode mode s ExecutableBytes hs hlen)
      intro b hb
      split
      · have h := hb.mp ‹_›
        simp [WP.spec_ok, h, ExecutableBytes, SubmoduleBytes]
      · have h2 := mt hb.mpr ‹_›
        apply WP.spec_bind (literal_spec _)
        intro s hs
        apply WP.spec_bind (holds_mode mode s SubmoduleBytes hs hlen)
        intro b hb
        split
        · have h := hb.mp ‹_›
          simp [WP.spec_ok, h, RegularBytes, ExecutableBytes, SubmoduleBytes]
        · have h3 := mt hb.mpr ‹_›
          simp [WP.spec_ok, h1, h2, h3]

/-- ルートの検査では読めない定義。 -/
def Uncovered : Definition → Prop
  | .CargoManifest root member => root = false ∧ member = false
  | .LockOrPackage root => root = false
  | .Shrinkwrap => True
  | .ForeignLock => True
  | .Policy => False

/-- ルートの検査では調べられない木の項目。 -/
def Unsupported (entry : TreeEntry) : Prop :=
  entry.mode = .Submodule ∨
  (entry.mode = .Irregular ∧ entry.definition ≠ none) ∨
  ∃ d, entry.definition = some d ∧ Uncovered d

/-- `fails_on_unsupported` の前提が成り立つ例（サブモジュールと、リンクにした許可一覧）。 -/
theorem unsupported_satisfiable :
    Unsupported ⟨.Submodule, none⟩ ∧ Unsupported ⟨.Irregular, some .Policy⟩ := by
  simp [Unsupported]

@[step]
theorem supported_spec (entry : TreeEntry) :
    entry.supported ⦃ b => b = true ↔ ¬Unsupported entry ⦄ := by
  rcases entry with ⟨mode, _ | d⟩
  · cases mode <;> simp [TreeEntry.supported, Unsupported]
  · cases mode <;> cases d <;>
      simp [TreeEntry.supported, Definition.covered, Unsupported, Uncovered]
    grind

/-- 調べられない項目がどの位置にあっても、走査は必ず拒否の位置を返す。 -/
theorem fails_on_unsupported (tree : Slice TreeEntry) (j : Nat) (hj : j < tree.length)
    (bad : Unsupported tree.val[j]) :
    TreeEntry.first_unsupported tree ⦃ result => result ≠ none ⦄ := by
  unfold TreeEntry.first_unsupported TreeEntry.first_unsupported_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => tree.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ j)
  · intro i hi
    unfold TreeEntry.first_unsupported_loop.body
    dsimp only
    split
    · step as ⟨d, hd⟩
      step as ⟨b, hb⟩
      split
      · rename_i ht
        have hne : i.val ≠ j := by
          intro heq
          subst j
          exact (hb.mp ht) (hd.symm ▸ bad)
        step as ⟨next, hn⟩
        exact ⟨by scalar_tac, by scalar_tac⟩
      · simp [WP.spec_ok]
    · exfalso
      scalar_tac
  · exact Nat.zero_le _

/-- 走査が返す位置の項目は、必ず調べられない項目である。調べられる木は拒否しない。 -/
theorem reports_only_unsupported (tree : Slice TreeEntry) :
    TreeEntry.first_unsupported tree ⦃ result =>
      ∀ i, result = some i → ∃ h : i.val < tree.length, Unsupported tree.val[i.val] ⦄ := by
  unfold TreeEntry.first_unsupported TreeEntry.first_unsupported_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => tree.length - i.val) (fun _ => True)
  · intro i _
    unfold TreeEntry.first_unsupported_loop.body
    dsimp only
    split
    · have hi : i.val < tree.length := by scalar_tac
      step as ⟨d, hd⟩
      step as ⟨b, hb⟩
      split
      · step as ⟨next, hn⟩
        scalar_tac
      · rename_i hf
        simp only [WP.spec_ok]
        rintro j ⟨rfl⟩
        exact ⟨hi, by by_contra hs; exact hf (hb.mpr (hd ▸ hs))⟩
    · simp [WP.spec_ok]
  · trivial

end fraktory_tool_decision.NpmLicenses
