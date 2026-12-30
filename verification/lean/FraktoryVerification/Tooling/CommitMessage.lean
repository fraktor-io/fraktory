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

end fraktory_tool_decision.CommitMessage
