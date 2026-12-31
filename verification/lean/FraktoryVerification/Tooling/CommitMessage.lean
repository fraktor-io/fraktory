import FraktoryVerification.Tooling.LocalGate
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-tool-decision/src/commit_message` の証明

コミットの文の 1 行ごとの判断が、日本語の文字、型の一覧、共著と AI の署名、`Lean 対象外:` の例外を
仕様どおりに扱うことを示す。文字列の構文の規則なので、対応する Quint のモデルは無い。
-/

namespace fraktory_tool_decision.CommitMessage

open commit_message.decide commit_message.fault

/-- ASCII の大文字を小文字として読んだ値。 -/
def fold (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- 大文字と小文字を区別せずに読んだ `line` の `s` の位置に `word` がある。 -/
def WordAt (line : List Std.U8) (s : Nat) (word : List Std.U8) : Prop :=
  s + word.length ≤ line.length ∧
  ∀ j (hj : j < word.length) (h : s + j < line.length), fold line[s + j].val = word[j].val

/-- `line` のどこかに `word` がある。 -/
def Contains (line word : List Std.U8) : Prop := ∃ s, s < line.length ∧ WordAt line s word

/-- UTF-8 の `i` の位置から、U+2E80〜U+FFFF か U+20000 以上の文字が始まる。 -/
def JapaneseAt (line : List Std.U8) (i : Nat) : Prop :=
  ∃ h : i < line.length,
    (line[i].val = 0xE2 ∧ ∃ h' : i + 1 < line.length, 0xBA ≤ line[i + 1].val) ∨
    (line[i].val = 0xF0 ∧ ∃ h' : i + 1 < line.length, 0xA0 ≤ line[i + 1].val) ∨
    (0xE2 < line[i].val ∧ line[i].val ≠ 0xF0)

def HasJapanese (line : List Std.U8) : Prop := ∃ i, JapaneseAt line i

@[step]
theorem lower_spec (b : Std.U8) : lower b ⦃ r => r.val = fold b.val ⦄ := by
  unfold lower fold
  step*

@[step]
theorem word_at_loop_spec (line : Slice Std.U8) (start : Std.Usize) (word : Slice Std.U8)
    (hb : start.val + word.length ≤ line.length) :
    word_at_loop line start word 0#usize ⦃ b => b = true ↔ WordAt line.val start.val word.val ⦄ := by
  unfold word_at_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => word.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ word.length ∧
      ∀ j (hj : j < word.val.length) (h : start.val + j < line.val.length), j < i.val →
        fold line.val[start.val + j].val = word.val[j].val)
  · rintro i ⟨hi, hpre⟩
    unfold word_at_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < word.length := by scalar_tac
      step as ⟨ p, hp ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      step as ⟨ w, hw ⟩
      have hx' : x = line.val[start.val + i.val]'(by scalar_tac) := by simp only [hx, hp]
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, hall⟩
        have h := hall i.val hlt' (by scalar_tac)
        rw [← hx', ← hy, ← hw] at h
        exact absurd (UScalar.eq_of_val_eq h) (by simpa using hne)
      · rename_i heq
        have heq' : y = w := UScalar.eq_of_val_eq (by simpa using heq)
        step as ⟨ n, hn ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj h hjn
        by_cases hji : j < i.val
        · exact hpre j hj h hji
        · have : j = i.val := by scalar_tac
          subst this
          rw [← hx', ← hy, ← hw, heq']
    · rename_i hge
      simp only [WP.spec_ok, true_iff]
      exact ⟨hb, fun j hj h => hpre j hj h (by scalar_tac)⟩
  · exact ⟨by simp, fun j _ _ h => absurd h (by simp)⟩

@[step]
theorem word_at_spec (line : Slice Std.U8) (start : Std.Usize) (word : Slice Std.U8) :
    word_at line start word ⦃ b => b = true ↔ WordAt line.val start.val word.val ⦄ := by
  unfold word_at
  dsimp only
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    scalar_tac
  · step as ⟨ d, hd ⟩
    split
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨h, _⟩
      scalar_tac
    · exact word_at_loop_spec line start word (by scalar_tac)

@[step]
theorem contains_word_spec (line word : Slice Std.U8) :
    contains_word line word ⦃ b => b = true ↔ Contains line.val word.val ⦄ := by
  unfold contains_word contains_word_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => line.length - i.val)
    (fun (i : Std.Usize) => ∀ s, s < i.val → ¬ WordAt line.val s word.val)
  · intro i hpre
    unfold contains_word_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ b, hb ⟩
      split
      · rename_i ht
        simp only [WP.spec_ok, true_iff]
        exact ⟨i.val, by scalar_tac, hb.mp ht⟩
      · rename_i hf
        step as ⟨ n, hn ⟩
        refine ⟨?_, by scalar_tac⟩
        intro s hs
        by_cases h : s < i.val
        · exact hpre s h
        · have : s = i.val := by scalar_tac
          subst this
          exact fun hw => hf (hb.mpr hw)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨s, hs, hw⟩
      exact hpre s (by scalar_tac) hw
  · intro s hs
    exact absurd hs (by simp)

@[step]
theorem japanese_at_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    japanese_at line i ⦃ b => b = true ↔ JapaneseAt line.val i.val ⦄ := by
  unfold japanese_at
  step as ⟨ lead, hl ⟩
  have hi' : i.val < line.val.length := hi
  have key : JapaneseAt line.val i.val ↔
      (lead.val = 0xE2 ∧ ∃ h' : i.val + 1 < line.val.length, 0xBA ≤ line.val[i.val + 1].val) ∨
      (lead.val = 0xF0 ∧ ∃ h' : i.val + 1 < line.val.length, 0xA0 ≤ line.val[i.val + 1].val) ∨
      (0xE2 < lead.val ∧ lead.val ≠ 0xF0) := by
    unfold JapaneseAt
    rw [hl]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi', h⟩⟩
  rw [key]
  clear key
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    scalar_tac
  · split
    · rename_i _ he
      have hv : lead.val = 0xE2 := by simp [he]
      step as ⟨ d, hd ⟩
      split
      · step as ⟨ n, hn ⟩
        step as ⟨ x, hx ⟩
        have hx' : x = line.val[i.val + 1]'(by scalar_tac) := by simp only [hx, hn]
        have hex : ∀ c : Nat, (∃ h' : i.val + 1 < line.val.length, c ≤ line.val[i.val + 1].val) ↔ c ≤ x.val :=
          fun c => ⟨fun ⟨_, h⟩ => hx' ▸ h, fun h => ⟨by scalar_tac, hx' ▸ h⟩⟩
        simp only [hex, hv]
        simp
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, hv]
        rintro (⟨_, h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> scalar_tac
    · split
      · rename_i _ _ he
        have hv : lead.val = 0xF0 := by simp [he]
        step as ⟨ d, hd ⟩
        split
        · step as ⟨ n, hn ⟩
          step as ⟨ x, hx ⟩
          have hx' : x = line.val[i.val + 1]'(by scalar_tac) := by simp only [hx, hn]
          have hex : ∀ c : Nat, (∃ h' : i.val + 1 < line.val.length, c ≤ line.val[i.val + 1].val) ↔ c ≤ x.val :=
            fun c => ⟨fun ⟨_, h⟩ => hx' ▸ h, fun h => ⟨by scalar_tac, hx' ▸ h⟩⟩
          simp only [hex, hv]
          simp
        · simp only [WP.spec_ok, Bool.false_eq_true, false_iff, hv]
          rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, h⟩)
          · scalar_tac
          · scalar_tac
          · exact absurd rfl h
      · simp only [WP.spec_ok, true_iff]
        exact Or.inr (Or.inr ⟨by scalar_tac, by scalar_tac⟩)

/-- 日本語の文字が 1 つでもあるときだけ `true` を返す。 -/
@[step]
theorem has_japanese_iff (line : Slice Std.U8) :
    has_japanese line ⦃ b => b = true ↔ HasJapanese line.val ⦄ := by
  unfold has_japanese has_japanese_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => line.length - i.val)
    (fun (i : Std.Usize) => ∀ s, s < i.val → ¬ JapaneseAt line.val s)
  · intro i hpre
    unfold has_japanese_loop.body
    dsimp only
    split
    · rename_i hlt
      step as ⟨ b, hb ⟩
      split
      · rename_i ht
        simp only [WP.spec_ok, true_iff]
        exact ⟨i.val, hb.mp ht⟩
      · rename_i hf
        step as ⟨ n, hn ⟩
        refine ⟨?_, by scalar_tac⟩
        intro s hs
        by_cases h : s < i.val
        · exact hpre s h
        · have : s = i.val := by scalar_tac
          subst this
          exact fun hw => hf (hb.mpr hw)
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨s, hs, hw⟩
      exact hpre s (by scalar_tac) ⟨hs, hw⟩
  · intro s hs
    exact absurd hs (by simp)

/-- 使ってよい型の一覧。 -/
def commitTypes : List (List Std.U8) := [
  [98#u8, 117#u8, 105#u8, 108#u8, 100#u8], -- build
  [99#u8, 104#u8, 111#u8, 114#u8, 101#u8], -- chore
  [99#u8, 105#u8], -- ci
  [100#u8, 111#u8, 99#u8, 115#u8], -- docs
  [102#u8, 101#u8, 97#u8, 116#u8], -- feat
  [102#u8, 105#u8, 120#u8], -- fix
  [102#u8, 111#u8, 114#u8, 109#u8, 97#u8, 108#u8], -- formal
  [112#u8, 101#u8, 114#u8, 102#u8], -- perf
  [114#u8, 101#u8, 102#u8, 97#u8, 99#u8, 116#u8, 111#u8, 114#u8], -- refactor
  [114#u8, 101#u8, 118#u8, 101#u8, 114#u8, 116#u8], -- revert
  [115#u8, 116#u8, 121#u8, 108#u8, 101#u8], -- style
  [116#u8, 101#u8, 115#u8, 116#u8]] -- test

/-- `subject` の先頭の `e` バイトが、型 `word` と同じ。 -/
def IsWord (subject : List Std.U8) (e : Nat) (word : List Std.U8) : Prop :=
  e = word.length ∧ WordAt subject 0 word

@[step]
theorem is_word_spec (subject : Slice Std.U8) (e : Std.Usize) (word : Slice Std.U8) :
    is_word subject e word ⦃ b => b = true ↔ IsWord subject.val e.val word.val ⦄ := by
  unfold is_word IsWord
  dsimp only
  split
  · rename_i h
    step as ⟨ b, hb ⟩
    have : e.val = word.val.length := by simp [h]
    simp [hb, this]
  · rename_i h
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h', _⟩
    exact h (UScalar.eq_of_val_eq (by simpa using h'))

/-- 型の判定は、一覧の型のどれかと同じときだけ `true` を返す。 -/
@[step]
theorem is_commit_type_iff (subject : Slice Std.U8) (e : Std.Usize) :
    is_commit_type subject e ⦃ b => b = true ↔ ∃ w ∈ commitTypes, IsWord subject.val e.val w ⦄ := by
  unfold is_commit_type
  step* <;> simp_all [commitTypes, Array.to_slice, Array.make]

/-- 共著の行の目印 `co-authored-by:`。 -/
def coAuthor : List Std.U8 :=
  [99#u8, 111#u8, 45#u8, 97#u8, 117#u8, 116#u8, 104#u8, 111#u8, 114#u8, 101#u8, 100#u8, 45#u8, 98#u8, 121#u8, 58#u8]

/-- AI の署名とみなす語句の一覧。 -/
def aiSignatures : List (List Std.U8) := [
  -- 🤖 generated
  [240#u8, 159#u8, 164#u8, 150#u8, 32#u8, 103#u8, 101#u8, 110#u8, 101#u8, 114#u8, 97#u8, 116#u8, 101#u8, 100#u8],
  -- generated with claude
  [103#u8, 101#u8, 110#u8, 101#u8, 114#u8, 97#u8, 116#u8, 101#u8, 100#u8, 32#u8, 119#u8, 105#u8, 116#u8,
   104#u8, 32#u8, 99#u8, 108#u8, 97#u8, 117#u8, 100#u8, 101#u8],
  -- generated with [claude
  [103#u8, 101#u8, 110#u8, 101#u8, 114#u8, 97#u8, 116#u8, 101#u8, 100#u8, 32#u8, 119#u8, 105#u8, 116#u8,
   104#u8, 32#u8, 91#u8, 99#u8, 108#u8, 97#u8, 117#u8, 100#u8, 101#u8],
  -- generated by claude
  [103#u8, 101#u8, 110#u8, 101#u8, 114#u8, 97#u8, 116#u8, 101#u8, 100#u8, 32#u8, 98#u8, 121#u8, 32#u8, 99#u8,
   108#u8, 97#u8, 117#u8, 100#u8, 101#u8],
  -- claude-session:
  [99#u8, 108#u8, 97#u8, 117#u8, 100#u8, 101#u8, 45#u8, 115#u8, 101#u8, 115#u8, 115#u8, 105#u8, 111#u8, 110#u8,
   58#u8],
  -- @anthropic.com
  [64#u8, 97#u8, 110#u8, 116#u8, 104#u8, 114#u8, 111#u8, 112#u8, 105#u8, 99#u8, 46#u8, 99#u8, 111#u8, 109#u8],
  -- @openai.com
  [64#u8, 111#u8, 112#u8, 101#u8, 110#u8, 97#u8, 105#u8, 46#u8, 99#u8, 111#u8, 109#u8],
  -- @cursor.com
  [64#u8, 99#u8, 117#u8, 114#u8, 115#u8, 111#u8, 114#u8, 46#u8, 99#u8, 111#u8, 109#u8]]

def AiSignature (line : List Std.U8) : Prop := ∃ w ∈ aiSignatures, Contains line w

/-- 署名の判定は、一覧の語句のどれかがあるときだけ `true` を返す。 -/
@[step]
theorem has_ai_signature_iff (line : Slice Std.U8) :
    has_ai_signature line ⦃ b => b = true ↔ AiSignature line.val ⦄ := by
  unfold has_ai_signature AiSignature
  step* <;> simp_all [aiSignatures, Array.to_slice, Array.make]

/-- `cargo xtask formal-evidence` が受け付ける `Lean 対象外:` の宣言。 -/
def Exemption (line : Slice Std.U8) : Prop :=
  ∃ r, local_gate.evidence.parse.parse_exemption_line line = ok (.Valid r)

@[step]
theorem attribution_fault_spec (line : Slice Std.U8) :
    attribution_fault line ⦃ r => r = none ↔ ¬ Contains line.val coAuthor ∧ ¬ AiSignature line.val ⦄ := by
  unfold attribution_fault
  step* <;> simp_all [coAuthor, Array.to_slice, Array.make]

@[step]
theorem is_exemption_spec (line : Slice Std.U8) :
    is_exemption line ⦃ b => b = true ↔ Exemption line ⦄ := by
  have h := LocalGate.parse_exemption_line_no_panic line
  unfold is_exemption Exemption
  generalize local_gate.evidence.parse.parse_exemption_line line = r at *
  cases r <;> simp_all
  rename_i v
  cases v <;> simp

/-- 本文の行は、署名が無く、日本語が無いか有効な `Lean 対象外:` の宣言であるときだけ通る。 -/
theorem body_accepted_iff (line : Slice Std.U8) :
    body_fault line ⦃ r => r = none ↔
      ¬ Contains line.val coAuthor ∧ ¬ AiSignature line.val ∧ (¬ HasJapanese line.val ∨ Exemption line) ⦄ := by
  unfold body_fault
  step*

/-- `: ` と、空白でない説明の先頭が `a` の位置にある。 -/
def DescriptionAt (l : List Std.U8) (a : Nat) : Prop :=
  ∃ h : a + 2 < l.length, l[a].val = 58 ∧ l[a + 1].val = 32 ∧ 32 < l[a + 2].val

/-- `s` から `e` までは、空であるか、空でも入れ子でもない `(<scope>)` である。 -/
def ScopeSpan (l : List Std.U8) (s e : Nat) : Prop :=
  (e = s ∧ ∀ h : s < l.length, l[s].val ≠ 40) ∨
  (s + 2 < e ∧ (∃ h : s < l.length, l[s].val = 40) ∧ (∃ h : e - 1 < l.length, l[e - 1].val = 41) ∧
    ∀ j (h : j < l.length), s < j → j < e - 1 → l[j].val ≠ 40 ∧ l[j].val ≠ 41)

/-- Conventional Commits の件名の形。`e` は型の終わり。 -/
def Conventional (l : List Std.U8) (e : Nat) : Prop :=
  0 < e ∧ ∃ a, ScopeSpan l e a ∧
    (DescriptionAt l a ∨ ((∃ h : a < l.length, l[a].val = 33) ∧ DescriptionAt l (a + 1)))

@[step]
theorem description_at_spec (subject : Slice Std.U8) (a : Std.Usize) :
    description_at subject a ⦃ b => b = true → DescriptionAt subject.val a.val ⦄ := by
  unfold description_at DescriptionAt
  step*

@[step]
theorem type_end_spec (subject : Slice Std.U8) :
    type_end subject ⦃ e => e.val ≤ subject.length ∧
      ∀ j (h : j < subject.val.length), j < e.val → 97 ≤ subject.val[j].val ∧ subject.val[j].val ≤ 122 ⦄ := by
  unfold type_end type_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => subject.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ subject.length ∧
      ∀ j (h : j < subject.val.length), j < i.val → 97 ≤ subject.val[j].val ∧ subject.val[j].val ≤ 122)
  · rintro i ⟨hi, hpre⟩
    unfold type_end_loop.body
    dsimp only
    split
    · step as ⟨ x, hx ⟩
      split
      · simpa only [WP.spec_ok] using And.intro hi hpre
      · split
        · simpa only [WP.spec_ok] using And.intro hi hpre
        · step as ⟨ n, hn ⟩
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          intro j h hj
          by_cases hji : j < i.val
          · exact hpre j h hji
          · have : j = i.val := by scalar_tac
            subst this
            rw [← hx]
            constructor <;> scalar_tac
    · simpa only [WP.spec_ok] using And.intro hi hpre
  · exact ⟨by simp, fun j _ h => absurd h (by simp)⟩

@[step]
theorem scope_end_spec (subject : Slice Std.U8) (s : Std.Usize) :
    scope_end subject s ⦃ r => ∀ e, r = some e → ScopeSpan subject.val s.val e.val ⦄ := by
  unfold scope_end
  dsimp only
  split
  · simp only [WP.spec_ok, Option.some.injEq]
    rintro e rfl
    exact Or.inl ⟨rfl, fun h => absurd h (by scalar_tac)⟩
  · step as ⟨ x, hx ⟩
    split
    · rename_i hne
      simp only [WP.spec_ok, Option.some.injEq]
      rintro e rfl
      refine Or.inl ⟨rfl, fun h => ?_⟩
      rw [← hx]
      intro hv
      exact absurd hv (by simpa using hne)
    · rename_i heq
      have hopen : subject.val[s.val]'(by scalar_tac) = 40#u8 := by
        rw [← hx]
        exact UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨ i0, hi0 ⟩
      unfold scope_end_loop
      apply loop.spec_decr_nat (fun (i : Std.Usize) => subject.length - i.val)
        (fun (i : Std.Usize) => s.val < i.val ∧
          ∀ j (h : j < subject.val.length), s.val < j → j < i.val →
            subject.val[j].val ≠ 40 ∧ subject.val[j].val ≠ 41)
      · rintro i ⟨hi, hpre⟩
        unfold scope_end_loop.body
        dsimp only
        split
        · step as ⟨ y, hy ⟩
          split
          · simp
          · split
            · rename_i hclose
              step as ⟨ k, hk ⟩
              split
              · simp
              · rename_i hik
                step as ⟨ n, hn ⟩
                intro e he
                simp only [Option.some.injEq] at he
                subst he
                have hik' : i.val ≠ k.val := fun h => hik (UScalar.eq_of_val_eq h)
                refine Or.inr ⟨by scalar_tac, ⟨by scalar_tac, by simp [hopen]⟩, ⟨by scalar_tac, ?_⟩, ?_⟩
                · simp only [hn, Nat.add_sub_cancel, ← hy, hclose]
                  rfl
                · intro j h h1 h2
                  exact hpre j h h1 (by scalar_tac)
            · step as ⟨ n, hn ⟩
              refine ⟨by scalar_tac, ?_, by scalar_tac⟩
              intro j h h1 h2
              by_cases hji : j < i.val
              · exact hpre j h h1 hji
              · have : j = i.val := by scalar_tac
                subst this
                rw [← hy]
                constructor <;> scalar_tac
        · simp
      · exact ⟨by scalar_tac, fun j _ h1 h2 => absurd h1 (by scalar_tac)⟩

@[step]
theorem is_conventional_spec (subject : Slice Std.U8) (e : Std.Usize) :
    is_conventional subject e ⦃ b => b = true → Conventional subject.val e.val ⦄ := by
  unfold is_conventional
  split
  · simp
  · rename_i hne
    have hpos : 0 < e.val := by scalar_tac
    step as ⟨ o, ho ⟩
    cases o with
    | none => simp
    | some a =>
      have hs := ho a rfl
      dsimp only
      split
      · step as ⟨ x, hx ⟩
        split
        · rename_i hbang
          step as ⟨ n, hn ⟩
          step as ⟨ b, hb ⟩
          refine ⟨hpos, a.val, hs, Or.inr ⟨⟨by scalar_tac, ?_⟩, hn ▸ hb ‹b = true›⟩⟩
          rw [← hx, hbang]
          rfl
        · step as ⟨ b, hb ⟩
          exact ⟨hpos, a.val, hs, Or.inl (hb ‹b = true›)⟩
      · step as ⟨ b, hb ⟩
        exact ⟨hpos, a.val, hs, Or.inl (hb ‹b = true›)⟩

@[step]
theorem form_fault_spec (subject : Slice Std.U8) :
    form_fault subject ⦃ r => r = none → ∃ e, Conventional subject.val e ∧
      ∃ w ∈ commitTypes, IsWord subject.val e w ⦄ := by
  unfold form_fault
  step as ⟨ e, _, _ ⟩
  step as ⟨ b, hb ⟩
  split
  · rename_i hc
    step as ⟨ t, ht ⟩
    split
    · rename_i hy
      simp only [WP.spec_ok]
      exact fun _ => ⟨e.val, hb hc, ht.mp hy⟩
    · simp
  · simp

/-- 件名が通るのは、署名も日本語も無く、一覧の型を使う Conventional Commits の形のときだけ。
`Lean 対象外:` の例外は件名には無い。 -/
theorem accepted_subject (subject : Slice Std.U8) :
    subject_fault subject ⦃ r => r = none →
      ¬ Contains subject.val coAuthor ∧ ¬ AiSignature subject.val ∧ ¬ HasJapanese subject.val ∧
      ∃ e, Conventional subject.val e ∧ ∃ w ∈ commitTypes, IsWord subject.val e w ⦄ := by
  unfold subject_fault
  step*

/-!
## `commit_message::verbose_diff::checked_message_len` の証明

`git commit -v` / `-vv` の差分除外判定が任意バイト列でパニックせず境界内（`0 ≤ r ≤ message.length`）を返し、
妥当な scissors＋差分ヘッダが無い入力（通常メッセージやコメントのみ EOF を含む）では切り捨てずに
`message.length` をそのまま返すこと（Fail-Closed）を示す。
-/

section VerboseDiff

open commit_message.verbose_diff

private theorem ok_of_spec {α : Type} {x : Result α} {P : α → Prop} (h : x ⦃ a => P a ⦄) :
    ∃ a, x = ok a ∧ P a := by
  cases x with
  | ret a => exact ⟨a, rfl, (WP.spec_ok a).mp h⟩
  | vis e k => exact False.elim ((WP.spec_vis e k).mp h)
  | div => exact False.elim (WP.spec_div.mp h)

private theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  have h' := congrArg (fun r => r ⦃ x => x = a ⦄) h
  exact (show b = a by simpa [WP.spec_ok] using h').symm

private theorem spec_bind_ok {α β : Type} {a : α} {f : α → Result β} {P : β → Prop}
    (h : f a ⦃ b => P b ⦄) : (do let x ← ok a; f x) ⦃ b => P b ⦄ :=
  WP.spec_bind ((WP.spec_ok a).mpr rfl) (fun _ hy => hy ▸ h)

@[step]
private theorem is_ascii_ws_no_panic (b : Std.U8) : is_ascii_ws b ⦃ _ => True ⦄ := by
  unfold is_ascii_ws; step*

@[step]
private theorem is_hex_digit_no_panic (b : Std.U8) : is_hex_digit b ⦃ _ => True ⦄ := by
  unfold is_hex_digit; step*

@[step]
private theorem is_ascii_alpha_no_panic (b : Std.U8) : is_ascii_alpha b ⦃ _ => True ⦄ := by
  unfold is_ascii_alpha; step*

@[step]
private theorem is_auto_comment_char_no_panic (b : Std.U8) : is_auto_comment_char b ⦃ _ => True ⦄ := by
  unfold is_auto_comment_char
  split <;> simp

@[step]
private theorem eq_at_loop_spec (bytes : Slice Std.U8) (at_idx : Std.Usize) (pat : Slice Std.U8) (i : Std.Usize)
    (_hb : at_idx.val + pat.length ≤ bytes.length) (hi : i.val ≤ pat.length) :
    eq_at_loop bytes at_idx pat i ⦃ _ => True ⦄ := by
  unfold eq_at_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => pat.length - idx.val)
    (fun (idx : Std.Usize) => idx.val ≤ pat.length)
  · intro idx hidx
    unfold eq_at_loop.body
    step*
  · exact hi

@[step]
private theorem eq_at_spec (bytes : Slice Std.U8) (at_idx end_idx : Std.Usize) (pat : Slice Std.U8) :
    eq_at bytes at_idx end_idx pat ⦃ b => b = true →
      at_idx.val + pat.length ≤ end_idx.val ∧ end_idx.val ≤ bytes.length ⦄ := by
  unfold eq_at; step*

@[step]
private theorem eq_range_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) (pat : Slice Std.U8) :
    eq_range bytes start end_idx pat ⦃ _ => True ⦄ := by
  unfold eq_range; step*

@[step]
private theorem ends_with_pat_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) (pat : Slice Std.U8) :
    ends_with_pat bytes start end_idx pat ⦃ b => b = true →
      start.val + pat.length ≤ end_idx.val ∧ end_idx.val ≤ bytes.length ⦄ := by
  unfold ends_with_pat; step*

@[step]
private theorem ranges_equal_loop_spec (bytes : Slice Std.U8) (a_start b_start len i : Std.Usize)
    (_ha : a_start.val + len.val ≤ bytes.length) (_hb : b_start.val + len.val ≤ bytes.length)
    (hi : i.val ≤ len.val) :
    ranges_equal_loop bytes a_start b_start len i ⦃ _ => True ⦄ := by
  unfold ranges_equal_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => len.val - idx.val)
    (fun (idx : Std.Usize) => idx.val ≤ len.val)
  · intro idx hidx
    unfold ranges_equal_loop.body
    step*
  · exact hi

@[step]
private theorem ranges_equal_no_panic (bytes : Slice Std.U8) (a_start b_start len : Std.Usize) :
    ranges_equal bytes a_start b_start len ⦃ _ => True ⦄ := by
  unfold ranges_equal; step*

@[step]
private theorem find_newline_loop_spec (bytes : Slice Std.U8) (i : Std.Usize)
    (hi : i.val ≤ bytes.length) :
    find_newline_loop bytes i ⦃ nl => i.val ≤ nl.val ∧ nl.val ≤ bytes.length ⦄ := by
  unfold find_newline_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => bytes.length - idx.val)
    (fun (idx : Std.Usize) => i.val ≤ idx.val ∧ idx.val ≤ bytes.length)
  · rintro idx ⟨h1, h2⟩
    unfold find_newline_loop.body
    step*
  · exact ⟨by scalar_tac, hi⟩

@[step]
private theorem find_newline_spec (bytes : Slice Std.U8) (from_idx : Std.Usize)
    (hfrom : from_idx.val ≤ bytes.length) :
    find_newline bytes from_idx ⦃ nl => from_idx.val ≤ nl.val ∧ nl.val ≤ bytes.length ⦄ := by
  unfold find_newline; step*

@[step]
private theorem line_content_end_spec (bytes : Slice Std.U8) (start nl : Std.Usize)
    (h1 : start.val ≤ nl.val) (h2 : nl.val ≤ bytes.length) :
    line_content_end bytes start nl ⦃ e => start.val ≤ e.val ∧ e.val ≤ nl.val ⦄ := by
  unfold line_content_end; step*

@[step]
private theorem is_valid_unquoted_path_loop_spec (bytes : Slice Std.U8) (end_idx i : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (hi : i.val ≤ end_idx.val) :
    is_valid_unquoted_path_loop bytes end_idx i ⦃ _ => True ⦄ := by
  unfold is_valid_unquoted_path_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => end_idx.val - idx.val)
    (fun (idx : Std.Usize) => idx.val ≤ end_idx.val)
  · intro idx hidx
    unfold is_valid_unquoted_path_loop.body
    step*
  · exact hi

@[step]
private theorem is_valid_unquoted_path_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_valid_unquoted_path bytes start end_idx ⦃ b => b = true → start.val < end_idx.val ∧ end_idx.val ≤ bytes.length ⦄ := by
  unfold is_valid_unquoted_path; step*

@[step]
private theorem parse_quoted_token_loop_spec (bytes : Slice Std.U8) (start end_idx i : Std.Usize) (esc : Bool)
    (_he : end_idx.val ≤ bytes.length) (h1 : start.val < i.val) (h2 : i.val ≤ end_idx.val) :
    parse_quoted_token_loop bytes start end_idx i esc ⦃ r => ∀ p, r = some p → start.val < p.val ∧ p.val ≤ end_idx.val ⦄ := by
  unfold parse_quoted_token_loop
  apply loop.spec_decr_nat (fun (st : Std.Usize × Bool) => end_idx.val - st.1.val)
    (fun (st : Std.Usize × Bool) => start.val < st.1.val ∧ st.1.val ≤ end_idx.val)
  · rintro ⟨idx, e⟩ ⟨hi1, hi2⟩
    unfold parse_quoted_token_loop.body
    step*
  · exact ⟨h1, h2⟩

@[step]
private theorem parse_quoted_token_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    parse_quoted_token bytes start end_idx ⦃ r => ∀ p, r = some p → start.val < p.val ∧ p.val ≤ end_idx.val ⦄ := by
  unfold parse_quoted_token; step*

@[step]
private theorem starts_with_prefix_slash_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    starts_with_prefix_slash bytes start end_idx ⦃ b => b = true →
      start.val + 3 ≤ end_idx.val ∧ end_idx.val ≤ bytes.length ⦄ := by
  unfold starts_with_prefix_slash; step*

@[step]
private theorem has_single_space_split_loop_spec (bytes : Slice Std.U8) (end_idx i spaces space_at : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (h1 : i.val ≤ end_idx.val) (h2 : spaces.val ≤ i.val)
    (h3 : spaces.val > 0 → space_at.val < end_idx.val) :
    has_single_space_split_loop bytes end_idx i spaces space_at ⦃ st =>
      st.1.val > 0 → st.2.val < end_idx.val ⦄ := by
  unfold has_single_space_split_loop
  apply loop.spec_decr_nat (fun (st : Std.Usize × Std.Usize × Std.Usize) => end_idx.val - st.1.val)
    (fun (st : Std.Usize × Std.Usize × Std.Usize) =>
      st.1.val ≤ end_idx.val ∧ st.2.1.val ≤ st.1.val ∧ (st.2.1.val > 0 → st.2.2.val < end_idx.val))
  · rintro ⟨idx, sp, sat⟩ ⟨hi1, hi2, hi3⟩
    unfold has_single_space_split_loop.body
    step*
    · split <;> step*
  · exact ⟨h1, h2, h3⟩

@[step]
private theorem has_single_space_split_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize)
    (h1 : start.val ≤ end_idx.val) (h2 : end_idx.val ≤ bytes.length) :
    has_single_space_split bytes start end_idx ⦃ _ => True ⦄ := by
  unfold has_single_space_split; step*

@[step]
private theorem has_prefix_slash_split_loop_spec (bytes : Slice Std.U8) (start end_idx i : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (h1 : i.val ≤ end_idx.val) :
    has_prefix_slash_split_loop bytes start end_idx i ⦃ _ => True ⦄ := by
  unfold has_prefix_slash_split_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => end_idx.val - idx.val)
    (fun (idx : Std.Usize) => idx.val ≤ end_idx.val)
  · intro idx hidx
    unfold has_prefix_slash_split_loop.body
    step*
  · exact h1

@[step]
private theorem has_prefix_slash_split_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    has_prefix_slash_split bytes start end_idx ⦃ _ => True ⦄ := by
  unfold has_prefix_slash_split; step*

@[step]
private theorem has_right_quoted_split_loop_spec (bytes : Slice Std.U8) (start end_idx i : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (h1 : i.val < end_idx.val) :
    has_right_quoted_split_loop bytes start end_idx i ⦃ _ => True ⦄ := by
  unfold has_right_quoted_split_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => end_idx.val - idx.val)
    (fun (idx : Std.Usize) => idx.val < end_idx.val)
  · intro idx hidx
    unfold has_right_quoted_split_loop.body
    step*
  · exact h1

@[step]
private theorem has_right_quoted_split_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize)
    (h1 : start.val < end_idx.val) (h2 : end_idx.val ≤ bytes.length) :
    has_right_quoted_split bytes start end_idx ⦃ _ => True ⦄ := by
  unfold has_right_quoted_split; step*

@[step]
private theorem is_two_diff_paths_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_two_diff_paths bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_two_diff_paths; step*

@[step]
private theorem is_git_diff_header_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_git_diff_header bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_git_diff_header; step*

@[step]
private theorem is_git_diff_meta_line_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_git_diff_meta_line bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_git_diff_meta_line; step*

@[step]
private theorem is_hex_oid_loop_spec (bytes : Slice Std.U8) (end_idx i : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (h1 : i.val ≤ end_idx.val) :
    is_hex_oid_loop bytes end_idx i ⦃ _ => True ⦄ := by
  unfold is_hex_oid_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => end_idx.val - idx.val)
    (fun (idx : Std.Usize) => idx.val ≤ end_idx.val)
  · intro idx hidx
    unfold is_hex_oid_loop.body
    step*
  · exact h1

@[step]
private theorem is_hex_oid_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_hex_oid bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_hex_oid; step*

@[step]
private theorem strip_submodule_tag_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize)
    (h1 : start.val ≤ end_idx.val) (h2 : end_idx.val ≤ bytes.length) :
    strip_submodule_tag bytes start end_idx ⦃ r => start.val ≤ r.val ∧ r.val ≤ end_idx.val ⦄ := by
  unfold strip_submodule_tag; step*

@[step]
private theorem find_last_space_loop_spec (bytes : Slice Std.U8) (start i : Std.Usize)
    (_he : i.val ≤ bytes.length) (h1 : start.val ≤ i.val) :
    find_last_space_loop bytes start i ⦃ r => ∀ p, r = some p → start.val ≤ p.val ∧ p.val < i.val ⦄ := by
  unfold find_last_space_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => idx.val - start.val)
    (fun (idx : Std.Usize) => start.val ≤ idx.val ∧ idx.val ≤ i.val)
  · rintro idx ⟨hi1, hi2⟩
    unfold find_last_space_loop.body
    step*
  · exact ⟨h1, by scalar_tac⟩

@[step]
private theorem find_last_space_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    find_last_space bytes start end_idx ⦃ r => ∀ p, r = some p → start.val ≤ p.val ∧ p.val < end_idx.val ⦄ := by
  unfold find_last_space; step*

@[step]
private theorem find_double_dot_loop_spec (bytes : Slice Std.U8) (end_idx i : Std.Usize)
    (_he : end_idx.val ≤ bytes.length) (h2 : i.val < end_idx.val) :
    find_double_dot_loop bytes end_idx i ⦃ r => ∀ p, r = some p → i.val ≤ p.val ∧ p.val + 1 < end_idx.val ⦄ := by
  unfold find_double_dot_loop
  apply loop.spec_decr_nat (fun (idx : Std.Usize) => end_idx.val - idx.val)
    (fun (idx : Std.Usize) => i.val ≤ idx.val ∧ idx.val < end_idx.val)
  · rintro idx ⟨hi1, hi2⟩
    unfold find_double_dot_loop.body
    step*
  · exact ⟨by scalar_tac, h2⟩

@[step]
private theorem find_double_dot_spec (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    find_double_dot bytes start end_idx ⦃ r => ∀ p, r = some p → start.val ≤ p.val ∧ p.val + 1 < end_idx.val ⦄ := by
  unfold find_double_dot; step*

@[step]
private theorem is_submodule_diff_header_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_submodule_diff_header bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_submodule_diff_header
  step*
  split
  · step*
    split <;> step*
  · step*

@[step]
private theorem is_submodule_diff_next_line_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize) :
    is_submodule_diff_next_line bytes start end_idx ⦃ _ => True ⦄ := by
  unfold is_submodule_diff_next_line; step*

@[step]
private theorem is_comment_line_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize)
    («prefix» : Slice Std.U8) (auto_byte : Std.U8) (use_auto : Bool) :
    is_comment_line bytes start end_idx «prefix» auto_byte use_auto ⦃ _ => True ⦄ := by
  unfold is_comment_line; step*

private theorem scissors_suffix_length : SCISSORS_SUFFIX.length = 53 := by
  unfold SCISSORS_SUFFIX
  simp [Array.to_slice, Array.make]

@[step]
private theorem match_scissors_line_no_panic (bytes : Slice Std.U8) (start end_idx : Std.Usize)
    («prefix» : Slice Std.U8) (auto_comment : Bool) :
    match_scissors_line bytes start end_idx «prefix» auto_comment ⦃ _ => True ⦄ := by
  have hsc := scissors_suffix_length
  unfold match_scissors_line; step*

@[step]
private theorem find_verbose_diff_start_loop_spec (bytes : Slice Std.U8) («prefix» : Slice Std.U8)
    (auto_byte : Std.U8) (use_auto : Bool) (offset : Std.Usize)
    (hoff : offset.val ≤ bytes.length) :
    find_verbose_diff_start_loop bytes «prefix» auto_byte use_auto offset ⦃ r =>
      ∀ d, r = some d → d.val < bytes.length ⦄ := by
  unfold find_verbose_diff_start_loop
  apply loop.spec_decr_nat (fun (off : Std.Usize) => bytes.length - off.val)
    (fun (off : Std.Usize) => off.val ≤ bytes.length)
  · intro off hle
    unfold find_verbose_diff_start_loop.body
    step*
    split <;> step*
  · exact hoff

@[step]
private theorem find_verbose_diff_start_spec (bytes : Slice Std.U8) (from_idx : Std.Usize)
    («prefix» : Slice Std.U8) (auto_byte : Std.U8) (use_auto : Bool)
    (hfrom : from_idx.val ≤ bytes.length) :
    find_verbose_diff_start bytes from_idx «prefix» auto_byte use_auto ⦃ r =>
      ∀ d, r = some d → d.val < bytes.length ⦄ := by
  unfold find_verbose_diff_start; step*

@[step]
private theorem checked_message_len_with_prefix_loop_bounds (message «prefix» : Slice Std.U8)
    (auto_comment : Bool) (offset : Std.Usize) (hoff : offset.val ≤ message.length) :
    checked_message_len_with_prefix_loop message «prefix» auto_comment offset ⦃ r => r.val ≤ message.length ⦄ := by
  unfold checked_message_len_with_prefix_loop
  apply loop.spec_decr_nat (fun (off : Std.Usize) => message.length - off.val)
    (fun (off : Std.Usize) => off.val ≤ message.length)
  · intro off hle
    unfold checked_message_len_with_prefix_loop.body
    step*
    split <;> step*
  · exact hoff

/-- `checked_message_len` は任意のバイト列・接頭辞・`auto_comment` でパニックせず、
常に `0 ≤ r ≤ message.length` の境界内の長さを返す。 -/
theorem checked_message_len_bounds (message comment_prefix : Slice Std.U8) (auto_comment : Bool) :
    checked_message_len message comment_prefix auto_comment ⦃ r => r.val ≤ message.length ⦄ := by
  unfold checked_message_len checked_message_len_with_prefix; step*

/-- 実効的なコメント接頭辞（空なら既定の `#`）。 -/
def effectiveCommentPrefix (comment_prefix : Slice Std.U8) : Slice Std.U8 :=
  if comment_prefix.length = 0 then DEFAULT_PREFIX else comment_prefix

/-- `message` 中に、一致する scissors 行とそれに続く妥当な verbose 差分ヘッダが存在する。 -/
def HasVerboseDiffAfterScissors (message «prefix» : Slice Std.U8) (auto_comment : Bool) : Prop :=
  ∃ offset : Std.Usize, offset.val < message.length ∧
    ∃ nl content_end next_offset auto_byte diff_offset,
      find_newline message offset = ok nl ∧
      line_content_end message offset nl = ok content_end ∧
      (if nl < Slice.len message then nl + 1#usize else ok (Slice.len message)) = ok next_offset ∧
      match_scissors_line message offset content_end «prefix» auto_comment = ok (some auto_byte) ∧
      find_verbose_diff_start message next_offset «prefix» auto_byte auto_comment = ok (some diff_offset)

/-- `message` 中に、一致する scissors 行が存在する。 -/
def HasScissorsLine (message «prefix» : Slice Std.U8) (auto_comment : Bool) : Prop :=
  ∃ offset : Std.Usize, offset.val < message.length ∧
    ∃ nl content_end auto_byte,
      find_newline message offset = ok nl ∧
      line_content_end message offset nl = ok content_end ∧
      match_scissors_line message offset content_end «prefix» auto_comment = ok (some auto_byte)

/-- scissors 以降の妥当な差分ヘッダが存在しない入力（コメントのみ EOF や通常メッセージ等）では、
`checked_message_len` は一切切り捨てず `message.length` をそのまま返す（Fail-Closed）。 -/
theorem checked_message_len_fail_closed (message comment_prefix : Slice Std.U8) (auto_comment : Bool)
    (hno : ¬ HasVerboseDiffAfterScissors message (effectiveCommentPrefix comment_prefix) auto_comment) :
    checked_message_len message comment_prefix auto_comment ⦃ r => r.val = message.length ⦄ := by
  have hwith : ∀ (pfx : Slice Std.U8), ¬ HasVerboseDiffAfterScissors message pfx auto_comment →
      checked_message_len_with_prefix message pfx auto_comment ⦃ r => r.val = message.length ⦄ := by
    intro pfx hnop
    unfold checked_message_len_with_prefix checked_message_len_with_prefix_loop
    apply loop.spec_decr_nat (fun (off : Std.Usize) => message.length - off.val)
      (fun (off : Std.Usize) => off.val ≤ message.length)
    · intro off hoff
      unfold checked_message_len_with_prefix_loop.body
      dsimp only
      split
      · rename_i hlt
        obtain ⟨nl, hnl_eq, hnl1, hnl2⟩ := ok_of_spec (find_newline_spec message off hoff)
        obtain ⟨ce, hce_eq, hce1, hce2⟩ := ok_of_spec (line_content_end_spec message off nl hnl1 hnl2)
        have hnext : (if nl < Slice.len message then nl + 1#usize else ok (Slice.len message)) ⦃ no =>
            off.val < no.val ∧ no.val ≤ message.length ⦄ := by
          split <;> step*
        obtain ⟨next_off, hnext_eq, hno1, hno2⟩ := ok_of_spec hnext
        obtain ⟨om, hom_eq, _⟩ := ok_of_spec (match_scissors_line_no_panic message off ce pfx auto_comment)
        rw [hnl_eq]; apply spec_bind_ok
        rw [hce_eq]; apply spec_bind_ok
        rw [hnext_eq]; apply spec_bind_ok
        rw [hom_eq]; apply spec_bind_ok
        cases om with
        | none =>
          simp only [WP.spec_ok]
          exact ⟨hno2, by scalar_tac⟩
        | some ab =>
          dsimp only
          obtain ⟨od, hod_eq, _⟩ := ok_of_spec (find_verbose_diff_start_spec message next_off pfx ab auto_comment hno2)
          rw [hod_eq]; apply spec_bind_ok
          cases od with
          | none =>
            simp only [WP.spec_ok]
            exact ⟨hno2, by scalar_tac⟩
          | some d =>
            exfalso
            exact hnop ⟨off, by scalar_tac, nl, ce, next_off, ab, d, hnl_eq, hce_eq, hnext_eq, hom_eq, hod_eq⟩
      · simp only [WP.spec_ok]; scalar_tac
    · scalar_tac
  unfold checked_message_len
  unfold effectiveCommentPrefix at hno
  step as ⟨ b, hb ⟩
  split
  · have hlen0 : comment_prefix.length = 0 := by simp_all
    simp only [hlen0, ↓reduceIte] at hno
    exact hwith DEFAULT_PREFIX hno
  · have hlenne : comment_prefix.length ≠ 0 := by simp_all
    simp only [hlenne, ↓reduceIte] at hno
    exact hwith comment_prefix hno

/-- scissors 行を一切含まない入力では、`checked_message_len` は `message.length` をそのまま返す。 -/
theorem checked_message_len_no_scissors (message comment_prefix : Slice Std.U8) (auto_comment : Bool)
    (hno : ¬ HasScissorsLine message (effectiveCommentPrefix comment_prefix) auto_comment) :
    checked_message_len message comment_prefix auto_comment ⦃ r => r.val = message.length ⦄ := by
  apply checked_message_len_fail_closed
  rintro ⟨off, hlt, nl, ce, _, ab, _, h1, h2, _, h4, _⟩
  exact hno ⟨off, hlt, nl, ce, ab, h1, h2, h4⟩

/-- 充足例 1: 1 バイトの通常メッセージ `"f"` は `¬ HasScissorsLine`（および `¬ HasVerboseDiffAfterScissors`）を
満たし、`checked_message_len` が `1` を返す（前提付き定理の非空充足例）。 -/
theorem witness_plain_message_no_scissors :
    let msg : Slice Std.U8 := (Array.make 1#usize [102#u8] (by decide)).to_slice
    ¬ HasScissorsLine msg (effectiveCommentPrefix DEFAULT_PREFIX) false ∧
    checked_message_len msg DEFAULT_PREFIX false ⦃ r => r.val = 1 ⦄ := by
  let msg : Slice Std.U8 := (Array.make 1#usize [102#u8] (by decide)).to_slice
  have hml : msg.length = 1 := by simp [msg, Array.to_slice, Array.make]
  have hsc := scissors_suffix_length
  have hno : ¬ HasScissorsLine msg (effectiveCommentPrefix DEFAULT_PREFIX) false := by
    rintro ⟨off, hlt, nl, ce, ab, h1, h2, h4⟩
    obtain ⟨nl', hnl_eq, hnl1, hnl2⟩ := ok_of_spec (find_newline_spec msg off (by scalar_tac))
    rw [h1] at hnl_eq
    have hnl_eq' := ok_inj hnl_eq
    subst hnl_eq'
    obtain ⟨ce', hce_eq, hce1, hce2⟩ := ok_of_spec (line_content_end_spec msg off nl hnl1 hnl2)
    rw [h2] at hce_eq
    have hce_eq' := ok_inj hce_eq
    subst hce_eq'
    obtain ⟨b, hb_eq, hb_spec⟩ := ok_of_spec (ends_with_pat_spec msg off ce SCISSORS_SUFFIX)
    cases b with
    | false =>
      have hspec : (match_scissors_line msg off ce (effectiveCommentPrefix DEFAULT_PREFIX) false) ⦃ x => x = none ⦄ := by
        unfold match_scissors_line
        rw [hb_eq]; apply spec_bind_ok
        simp only [Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
      rw [h4] at hspec
      have hnone : some ab = none := (WP.spec_ok (some ab)).mp hspec
      cases hnone
    | true =>
      have ⟨hle, _⟩ := hb_spec rfl
      scalar_tac
  refine ⟨hno, ?_⟩
  have hres := checked_message_len_no_scissors msg DEFAULT_PREFIX false hno
  simpa [hml] using hres

/-- 1 行目が一致する scissors 行で、直後に妥当な verbose 差分ヘッダがある場合、
`checked_message_len` はその差分開始位置 `diff_offset < message.length` で切り捨てる。 -/
theorem checked_message_len_truncates_at_first_line
    (message comment_prefix : Slice Std.U8) (auto_comment : Bool)
    (nl content_end next_offset diff_offset : Std.Usize) (auto_byte : Std.U8)
    (hnonempty : 0 < message.length)
    (hnl : find_newline message 0#usize = ok nl)
    (hce : line_content_end message 0#usize nl = ok content_end)
    (hnext : (if nl < Slice.len message then nl + 1#usize else ok (Slice.len message)) = ok next_offset)
    (hsc : match_scissors_line message 0#usize content_end (effectiveCommentPrefix comment_prefix) auto_comment = ok (some auto_byte))
    (hdiff : find_verbose_diff_start message next_offset (effectiveCommentPrefix comment_prefix) auto_byte auto_comment = ok (some diff_offset)) :
    checked_message_len message comment_prefix auto_comment ⦃ r => r = diff_offset ∧ r.val < message.length ⦄ := by
  have hlt_diff : diff_offset.val < message.length := by
    obtain ⟨nl', hnl_eq, hnl1, hnl2⟩ := ok_of_spec (find_newline_spec message 0#usize (by scalar_tac))
    rw [hnl] at hnl_eq
    have := ok_inj hnl_eq; subst this
    have hno : (if nl < Slice.len message then nl + 1#usize else ok (Slice.len message)) ⦃ no => no.val ≤ message.length ⦄ := by
      split <;> step*
    obtain ⟨no', hno_eq, hno_le⟩ := ok_of_spec hno
    rw [hnext] at hno_eq
    have := ok_inj hno_eq; subst this
    obtain ⟨od, hod_eq, hod_spec⟩ := ok_of_spec
      (find_verbose_diff_start_spec message next_offset (effectiveCommentPrefix comment_prefix) auto_byte auto_comment hno_le)
    rw [hdiff] at hod_eq
    have := ok_inj hod_eq; subst this
    exact hod_spec diff_offset rfl
  have hwith : ∀ (pfx : Slice Std.U8),
      match_scissors_line message 0#usize content_end pfx auto_comment = ok (some auto_byte) →
      find_verbose_diff_start message next_offset pfx auto_byte auto_comment = ok (some diff_offset) →
      checked_message_len_with_prefix message pfx auto_comment ⦃ r => r = diff_offset ∧ r.val < message.length ⦄ := by
    intro pfx hsc' hdiff'
    unfold checked_message_len_with_prefix checked_message_len_with_prefix_loop
    apply loop.spec_decr_nat (fun (off : Std.Usize) => message.length - off.val)
      (fun (off : Std.Usize) => off = 0#usize)
    · intro off hoff
      unfold checked_message_len_with_prefix_loop.body
      dsimp only
      rw [hoff]
      have h0lt : (0#usize : Std.Usize) < Slice.len message := by scalar_tac
      simp only [h0lt, ↓reduceIte]
      rw [hnl]; apply spec_bind_ok
      rw [hce]; apply spec_bind_ok
      rw [hnext]; apply spec_bind_ok
      rw [hsc']; apply spec_bind_ok
      dsimp only
      rw [hdiff']; apply spec_bind_ok
      dsimp only
      simp only [WP.spec_ok, true_and]
      exact hlt_diff
    · rfl
  unfold checked_message_len
  unfold effectiveCommentPrefix at hsc hdiff
  step as ⟨ b, hb ⟩
  split
  · have hlen0 : comment_prefix.length = 0 := by simp_all
    simp only [hlen0, ↓reduceIte] at hsc hdiff
    exact hwith DEFAULT_PREFIX hsc hdiff
  · have hlenne : comment_prefix.length ≠ 0 := by simp_all
    simp only [hlenne, ↓reduceIte] at hsc hdiff
    exact hwith comment_prefix hsc hdiff

private theorem find_newline_at (bytes : Slice Std.U8) (from_idx k : Std.Usize)
    (h1 : from_idx.val ≤ k.val) (h2 : k.val < bytes.length)
    (hk : bytes.val[k.val] = 10#u8)
    (hno : ∀ j (hj : j < bytes.val.length), from_idx.val ≤ j → j < k.val → bytes.val[j] ≠ 10#u8) :
    find_newline bytes from_idx ⦃ nl => nl = k ⦄ := by
  unfold find_newline find_newline_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => k.val - i.val)
    (fun (i : Std.Usize) => from_idx.val ≤ i.val ∧ i.val ≤ k.val)
  · rintro i ⟨hi1, hi2⟩
    unfold find_newline_loop.body
    dsimp only
    have hlt : i < Slice.len bytes := by scalar_tac
    simp only [hlt, ↓reduceIte]
    step as ⟨ x, hx ⟩
    by_cases heq : i.val = k.val
    · have hx10 : x = 10#u8 := by rw [hx]; simpa [heq] using hk
      simp only [hx10, ↓reduceIte, WP.spec_ok]
      exact UScalar.eq_of_val_eq heq
    · have hne10 : x ≠ 10#u8 := by
        rw [hx]
        exact hno i.val (by scalar_tac) hi1 (by scalar_tac)
      simp only [hne10, ↓reduceIte]
      step as ⟨ n, hn ⟩
      exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  · exact ⟨by scalar_tac, h1⟩

private theorem eq_at_true (bytes : Slice Std.U8) (at_idx end_idx : Std.Usize) (pat : Slice Std.U8)
    (h1 : at_idx.val + pat.length ≤ end_idx.val) (h2 : end_idx.val ≤ bytes.length)
    (heq : ∀ j (hj : j < pat.val.length) (h : at_idx.val + j < bytes.val.length),
      bytes.val[at_idx.val + j] = pat.val[j]) :
    eq_at bytes at_idx end_idx pat ⦃ b => b = true ⦄ := by
  unfold eq_at
  dsimp only
  have hle1 : ¬ at_idx > end_idx := by scalar_tac
  have hle2 : ¬ end_idx > Slice.len bytes := by scalar_tac
  simp only [hle1, hle2, ↓reduceIte]
  step as ⟨ d, hd ⟩
  have hle3 : ¬ d < Slice.len pat := by scalar_tac
  simp only [hle3, ↓reduceIte]
  unfold eq_at_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => pat.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ pat.length)
  · intro i hi
    unfold eq_at_loop.body
    dsimp only
    split
    · step as ⟨ p, hp ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ y, hy ⟩
      have hxy : x = y := by
        rw [hx, hy]
        simpa [hp] using heq i.val (by scalar_tac) (by scalar_tac)
      simp only [hxy, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      step as ⟨ n, hn ⟩
      exact ⟨by scalar_tac, by scalar_tac⟩
    · simp only [WP.spec_ok]
  · scalar_tac

private def witnessVerboseDiffBytes : List Std.U8 :=
  [35#u8, 32#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8,
   45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 32#u8, 62#u8,
   56#u8, 32#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8,
   45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 45#u8, 10#u8,
   100#u8, 105#u8, 102#u8, 102#u8, 32#u8, 45#u8, 45#u8, 99#u8, 99#u8, 32#u8, 120#u8, 10#u8,
   105#u8, 110#u8, 100#u8, 101#u8, 120#u8, 32#u8, 48#u8, 46#u8, 46#u8, 49#u8, 10#u8]

private theorem witnessVerboseDiffBytes_length : witnessVerboseDiffBytes.length = 78 := by decide
private theorem wv_b54 : witnessVerboseDiffBytes[54] = 10#u8 := by decide
private theorem wv_no0 : ∀ k : Fin 54, witnessVerboseDiffBytes[k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) ≠ 10#u8 := by decide
private theorem wv_b53 : witnessVerboseDiffBytes[53] ≠ 13#u8 := by decide
private theorem wv_sc : ∀ k : Fin 53,
    witnessVerboseDiffBytes[1 + k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) =
    SCISSORS_SUFFIX.val[k.val]'(by unfold SCISSORS_SUFFIX; simp [Array.to_slice, Array.make]) := by
  intro k; unfold SCISSORS_SUFFIX; simp only [Array.to_slice, Array.make]; revert k; decide
private theorem wv_b0 : witnessVerboseDiffBytes[0] = 35#u8 := by decide
private theorem wv_b66 : witnessVerboseDiffBytes[66] = 10#u8 := by decide
private theorem wv_no1 : ∀ k : Fin 11, witnessVerboseDiffBytes[55 + k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) ≠ 10#u8 := by decide
private theorem wv_b65 : witnessVerboseDiffBytes[65] ≠ 13#u8 := by decide
private theorem wv_gh : ∀ k : Fin 10, witnessVerboseDiffBytes[55 + k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) =
    ([100#u8, 105#u8, 102#u8, 102#u8, 32#u8, 45#u8, 45#u8, 99#u8, 99#u8, 32#u8] : List Std.U8)[k.val] := by decide
private theorem wv_b77 : witnessVerboseDiffBytes[77] = 10#u8 := by decide
private theorem wv_no2 : ∀ k : Fin 10, witnessVerboseDiffBytes[67 + k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) ≠ 10#u8 := by decide
private theorem wv_b76 : witnessVerboseDiffBytes[76] ≠ 13#u8 := by decide
private theorem wv_meta : ∀ k : Fin 6, witnessVerboseDiffBytes[67 + k.val]'(by rw [witnessVerboseDiffBytes_length]; omega) =
    ([105#u8, 110#u8, 100#u8, 101#u8, 120#u8, 32#u8] : List Std.U8)[k.val] := by decide

private def witnessVerboseDiffSlice : Slice Std.U8 :=
  (Array.make 78#usize witnessVerboseDiffBytes (by decide)).to_slice

/-- 充足例 2: `# ------------------------ >8 ------------------------\ndiff --cc x\nindex 0..1\n`
（78 バイト）は `checked_message_len_truncates_at_first_line` の肯定前提を満たし、
差分ヘッダ行の開始位置 `55 < 78` で切り捨てる（non-vacuous truncation witness）。 -/
theorem witness_verbose_diff_truncated :
    checked_message_len witnessVerboseDiffSlice DEFAULT_PREFIX false ⦃ r =>
      r = 55#usize ∧ r.val < witnessVerboseDiffSlice.length ⦄ := by
  have hml : witnessVerboseDiffSlice.length = 78 := by
    simp [witnessVerboseDiffSlice, Array.to_slice, Array.make, witnessVerboseDiffBytes_length]
  have hval : witnessVerboseDiffSlice.val = witnessVerboseDiffBytes := by
    simp [witnessVerboseDiffSlice, Array.to_slice, Array.make]
  have hnl0 : find_newline witnessVerboseDiffSlice 0#usize = ok 54#usize := by
    have hk : witnessVerboseDiffSlice.val[54]'(by scalar_tac) = 10#u8 := by simpa [hval] using wv_b54
    have hno : ∀ j (hj : j < witnessVerboseDiffSlice.val.length), 0 ≤ j → j < 54 →
        witnessVerboseDiffSlice.val[j] ≠ 10#u8 := by
      intro j _ _ hlt; simpa [hval] using wv_no0 ⟨j, hlt⟩
    obtain ⟨nl, hnl_eq, hnl⟩ := ok_of_spec (find_newline_at witnessVerboseDiffSlice 0#usize 54#usize
      (by decide) (by rw [hml]; decide) hk hno)
    subst hnl; exact hnl_eq
  have hce0 : line_content_end witnessVerboseDiffSlice 0#usize 54#usize = ok 54#usize := by
    have hsp : line_content_end witnessVerboseDiffSlice 0#usize 54#usize ⦃ e => e = 54#usize ⦄ := by
      unfold line_content_end
      have hgt : (54#usize : Std.Usize) > 0#usize := by decide
      have hle : (54#usize : Std.Usize) ≤ Slice.len witnessVerboseDiffSlice := by scalar_tac
      simp only [hgt, hle, ↓reduceIte]
      step as ⟨ p, hp ⟩
      step as ⟨ x, hx ⟩
      have hxne : x ≠ 13#u8 := by
        have hp53 : p.val = 53 := by scalar_tac
        simpa [hx, hp53, hval] using wv_b53
      simp only [hxne, ↓reduceIte, WP.spec_ok]
    obtain ⟨e, he_eq, he⟩ := ok_of_spec hsp
    subst he; exact he_eq
  have hnext0 : (if (54#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice then (54#usize : Std.Usize) + 1#usize
      else ok (Slice.len witnessVerboseDiffSlice)) = ok 55#usize := by
    have hlt : (54#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice := by scalar_tac
    simp only [hlt, ↓reduceIte]
    have hsp : ((54#usize : Std.Usize) + 1#usize) ⦃ r => r = 55#usize ⦄ := by step*
    obtain ⟨r, hr_eq, hr⟩ := ok_of_spec hsp
    subst hr; exact hr_eq
  have hsc0 : match_scissors_line witnessVerboseDiffSlice 0#usize 54#usize
      (effectiveCommentPrefix DEFAULT_PREFIX) false = ok (some 0#u8) := by
    have heff : effectiveCommentPrefix DEFAULT_PREFIX = DEFAULT_PREFIX := by
      unfold effectiveCommentPrefix DEFAULT_PREFIX
      simp [Array.to_slice, Array.make]
    rw [heff]
    have hsc := scissors_suffix_length
    have hends : ends_with_pat witnessVerboseDiffSlice 0#usize 54#usize SCISSORS_SUFFIX = ok true := by
      have hsp : ends_with_pat witnessVerboseDiffSlice 0#usize 54#usize SCISSORS_SUFFIX ⦃ b => b = true ⦄ := by
        unfold ends_with_pat
        dsimp only
        have h1 : (0#usize : Std.Usize) ≤ 54#usize := by decide
        have h2 : (54#usize : Std.Usize) ≤ Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [h1, h2, ↓reduceIte]
        step as ⟨ d, hd ⟩
        have h3 : d ≥ Slice.len SCISSORS_SUFFIX := by scalar_tac
        simp only [h3, ↓reduceIte]
        step as ⟨ s, hs ⟩
        have hs1 : s = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
        rw [hs1]
        exact eq_at_true witnessVerboseDiffSlice 1#usize 54#usize SCISSORS_SUFFIX (by scalar_tac) (by scalar_tac)
          (fun j hj _ => by simpa [hval] using wv_sc ⟨j, by simpa [hsc] using hj⟩)
      obtain ⟨b, hb_eq, hb⟩ := ok_of_spec hsp
      subst hb; exact hb_eq
    have heqr : eq_range witnessVerboseDiffSlice 0#usize 1#usize DEFAULT_PREFIX = ok true := by
      have hsp : eq_range witnessVerboseDiffSlice 0#usize 1#usize DEFAULT_PREFIX ⦃ b => b = true ⦄ := by
        unfold eq_range
        dsimp only
        have h1 : (0#usize : Std.Usize) ≤ 1#usize := by decide
        have h2 : (1#usize : Std.Usize) ≤ Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [h1, h2, ↓reduceIte]
        step as ⟨ d, hd ⟩
        have hdp : DEFAULT_PREFIX.length = 1 := by unfold DEFAULT_PREFIX; simp [Array.to_slice, Array.make]
        have h3 : d = Slice.len DEFAULT_PREFIX := UScalar.eq_of_val_eq (by scalar_tac)
        simp only [h3, ↓reduceIte]
        exact eq_at_true witnessVerboseDiffSlice 0#usize 1#usize DEFAULT_PREFIX (by scalar_tac) (by scalar_tac)
          (fun j hj _ => by
            have : j = 0 := by scalar_tac
            subst this; unfold DEFAULT_PREFIX; simpa [hval, Array.to_slice, Array.make] using wv_b0)
      obtain ⟨b, hb_eq, hb⟩ := ok_of_spec hsp
      subst hb; exact hb_eq
    have hsp : match_scissors_line witnessVerboseDiffSlice 0#usize 54#usize DEFAULT_PREFIX false ⦃ r => r = some 0#u8 ⦄ := by
      unfold match_scissors_line
      rw [hends]; apply spec_bind_ok
      simp only [↓reduceIte]
      step as ⟨ pe, hpe ⟩
      have hpe1 : pe = 1#usize := UScalar.eq_of_val_eq (by scalar_tac)
      simp only [Bool.false_eq_true, ↓reduceIte, hpe1]
      rw [heqr]; apply spec_bind_ok
      simp only [↓reduceIte, WP.spec_ok]
    obtain ⟨r, hr_eq, hr⟩ := ok_of_spec hsp
    subst hr; exact hr_eq
  have hdiff0 : find_verbose_diff_start witnessVerboseDiffSlice 55#usize
      (effectiveCommentPrefix DEFAULT_PREFIX) 0#u8 false = ok (some 55#usize) := by
    have hnl1 : find_newline witnessVerboseDiffSlice 55#usize = ok 66#usize := by
      have hk : witnessVerboseDiffSlice.val[66]'(by scalar_tac) = 10#u8 := by simpa [hval] using wv_b66
      have hno : ∀ j (hj : j < witnessVerboseDiffSlice.val.length), 55 ≤ j → j < 66 →
          witnessVerboseDiffSlice.val[j] ≠ 10#u8 := by
        intro j _ h1 h2
        simpa [hval, Nat.add_sub_cancel' h1] using wv_no1 ⟨j - 55, by omega⟩
      obtain ⟨nl, hnl_eq, hnl⟩ := ok_of_spec (find_newline_at witnessVerboseDiffSlice 55#usize 66#usize
        (by decide) (by rw [hml]; decide) hk hno)
      subst hnl; exact hnl_eq
    have hce1 : line_content_end witnessVerboseDiffSlice 55#usize 66#usize = ok 66#usize := by
      have hsp : line_content_end witnessVerboseDiffSlice 55#usize 66#usize ⦃ e => e = 66#usize ⦄ := by
        unfold line_content_end
        have hgt : (66#usize : Std.Usize) > 55#usize := by decide
        have hle : (66#usize : Std.Usize) ≤ Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [hgt, hle, ↓reduceIte]
        step as ⟨ p, hp ⟩
        step as ⟨ x, hx ⟩
        have hxne : x ≠ 13#u8 := by
          have hp65 : p.val = 65 := by scalar_tac
          simpa [hx, hp65, hval] using wv_b65
        simp only [hxne, ↓reduceIte, WP.spec_ok]
      obtain ⟨e, he_eq, he⟩ := ok_of_spec hsp
      subst he; exact he_eq
    have hnext1 : (if (66#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice then (66#usize : Std.Usize) + 1#usize
        else ok (Slice.len witnessVerboseDiffSlice)) = ok 67#usize := by
      have hlt : (66#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice := by scalar_tac
      simp only [hlt, ↓reduceIte]
      have hsp : ((66#usize : Std.Usize) + 1#usize) ⦃ r => r = 67#usize ⦄ := by step*
      obtain ⟨r, hr_eq, hr⟩ := ok_of_spec hsp
      subst hr; exact hr_eq
    have hgh : is_git_diff_header witnessVerboseDiffSlice 55#usize 66#usize = ok true := by
      have hsp : is_git_diff_header witnessVerboseDiffSlice 55#usize 66#usize ⦃ b => b = true ⦄ := by
        unfold is_git_diff_header
        step as ⟨ s1, hs1 ⟩
        have hb1 : eq_at witnessVerboseDiffSlice 55#usize 66#usize s1 ⦃ b => b = true ⦄ :=
          eq_at_true witnessVerboseDiffSlice 55#usize 66#usize s1
            (by simp [hs1, Array.to_slice, Array.make]) (by scalar_tac) (fun j hj _ => by
              have hj10 : j < 10 := by simpa [hs1, Array.to_slice, Array.make] using hj
              simpa [hval, hs1, Array.to_slice, Array.make] using wv_gh ⟨j, hj10⟩)
        obtain ⟨b1, hb1_eq, hb1'⟩ := ok_of_spec hb1
        rw [hb1_eq]; apply spec_bind_ok
        simp only [hb1', ↓reduceIte]
        step as ⟨ d, hd ⟩
        have hd11 : d = 11#usize := UScalar.eq_of_val_eq (by scalar_tac)
        rw [hd11]; decide
      obtain ⟨b, hb_eq, hb⟩ := ok_of_spec hsp
      subst hb; exact hb_eq
    have hnl2 : find_newline witnessVerboseDiffSlice 67#usize = ok 77#usize := by
      have hk : witnessVerboseDiffSlice.val[77]'(by scalar_tac) = 10#u8 := by simpa [hval] using wv_b77
      have hno : ∀ j (hj : j < witnessVerboseDiffSlice.val.length), 67 ≤ j → j < 77 →
          witnessVerboseDiffSlice.val[j] ≠ 10#u8 := by
        intro j _ h1 h2
        simpa [hval, Nat.add_sub_cancel' h1] using wv_no2 ⟨j - 67, by omega⟩
      obtain ⟨nl, hnl_eq, hnl⟩ := ok_of_spec (find_newline_at witnessVerboseDiffSlice 67#usize 77#usize
        (by decide) (by rw [hml]; decide) hk hno)
      subst hnl; exact hnl_eq
    have hce2 : line_content_end witnessVerboseDiffSlice 67#usize 77#usize = ok 77#usize := by
      have hsp : line_content_end witnessVerboseDiffSlice 67#usize 77#usize ⦃ e => e = 77#usize ⦄ := by
        unfold line_content_end
        have hgt : (77#usize : Std.Usize) > 67#usize := by decide
        have hle : (77#usize : Std.Usize) ≤ Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [hgt, hle, ↓reduceIte]
        step as ⟨ p, hp ⟩
        step as ⟨ x, hx ⟩
        have hxne : x ≠ 13#u8 := by
          have hp76 : p.val = 76 := by scalar_tac
          simpa [hx, hp76, hval] using wv_b76
        simp only [hxne, ↓reduceIte, WP.spec_ok]
      obtain ⟨e, he_eq, he⟩ := ok_of_spec hsp
      subst he; exact he_eq
    have hmeta : is_git_diff_meta_line witnessVerboseDiffSlice 67#usize 77#usize = ok true := by
      have hsp : is_git_diff_meta_line witnessVerboseDiffSlice 67#usize 77#usize ⦃ b => b = true ⦄ := by
        unfold is_git_diff_meta_line
        step as ⟨ s1, hs1 ⟩
        have hb1 : eq_at witnessVerboseDiffSlice 67#usize 77#usize s1 ⦃ b => b = true ⦄ :=
          eq_at_true witnessVerboseDiffSlice 67#usize 77#usize s1
            (by simp [hs1, Array.to_slice, Array.make]) (by scalar_tac) (fun j hj _ => by
              have hj6 : j < 6 := by simpa [hs1, Array.to_slice, Array.make] using hj
              simpa [hval, hs1, Array.to_slice, Array.make] using wv_meta ⟨j, hj6⟩)
        obtain ⟨b1, hb1_eq, hb1'⟩ := ok_of_spec hb1
        rw [hb1_eq]; apply spec_bind_ok
        simp only [hb1', ↓reduceIte, WP.spec_ok]
      obtain ⟨b, hb_eq, hb⟩ := ok_of_spec hsp
      subst hb; exact hb_eq
    have hsp : find_verbose_diff_start witnessVerboseDiffSlice 55#usize
        (effectiveCommentPrefix DEFAULT_PREFIX) 0#u8 false ⦃ r => r = some 55#usize ⦄ := by
      unfold find_verbose_diff_start find_verbose_diff_start_loop
      apply loop.spec_decr_nat (fun (off : Std.Usize) => witnessVerboseDiffSlice.length - off.val)
        (fun (off : Std.Usize) => off = 55#usize)
      · intro off hoff
        unfold find_verbose_diff_start_loop.body
        dsimp only
        rw [hoff]
        have hlt55 : (55#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [hlt55, ↓reduceIte]
        rw [hnl1]; apply spec_bind_ok
        rw [hce1]; apply spec_bind_ok
        rw [hnext1]; apply spec_bind_ok
        rw [hgh]; apply spec_bind_ok
        have hlt67 : (67#usize : Std.Usize) < Slice.len witnessVerboseDiffSlice := by scalar_tac
        simp only [↓reduceIte, hlt67]
        rw [hnl2]; apply spec_bind_ok
        rw [hce2]; apply spec_bind_ok
        rw [hmeta]; apply spec_bind_ok
        simp only [↓reduceIte, WP.spec_ok]
      · rfl
    obtain ⟨r, hr_eq, hr⟩ := ok_of_spec hsp
    subst hr; exact hr_eq
  exact checked_message_len_truncates_at_first_line witnessVerboseDiffSlice DEFAULT_PREFIX false
    54#usize 54#usize 55#usize 55#usize 0#u8 (by scalar_tac) hnl0 hce0 hnext0 hsc0 hdiff0

end VerboseDiff

end fraktory_tool_decision.CommitMessage
