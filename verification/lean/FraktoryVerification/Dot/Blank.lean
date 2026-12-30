import FraktoryVerification.Generated.FraktoryDot
import FraktoryVerification.Dot.StringLiteral
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-dot/src/lexer.rs` の空白とコメントの証明

`skip_blank` がどのバイト列でも panic せず、次のとおりに動くことを示す。

- 返す位置までは、空白、行コメント、ブロックコメントの並びである。
- 返す位置は、空白でもコメントの始まりでもない。
- 行コメントは改行か入力の終わりまで、ブロックコメントは最初の `*/` まで。`/*/` は閉じていない。

文字列の構文の規則なので、対応する Quint のモデルは無い。
-/

namespace fraktory_dot

open lexer

/-- 空白のバイト: スペース、タブ、CR、LF。 -/
def IsSpace (b : Std.U8) : Prop := b = 32#u8 ∨ b = 9#u8 ∨ b = 13#u8 ∨ b = 10#u8

/-- `k` の位置に `*/` がある。 -/
def EndMark (l : List Std.U8) (k : Nat) : Prop := l[k]? = some 42#u8 ∧ l[k + 1]? = some 47#u8

/-- `i` から始まる行コメントの後が `e`: 最初の改行か、入力の終わり。 -/
def LineComment (l : List Std.U8) (i e : Nat) : Prop :=
  l[i]? = some 47#u8 ∧ l[i + 1]? = some 47#u8 ∧ i + 2 ≤ e ∧ (∀ k, i + 2 ≤ k → k < e → l[k]? ≠ some 10#u8) ∧
    (l[e]? = some 10#u8 ∨ e = l.length)

/-- `i` から `/*` が始まる。 -/
def OpensBlock (l : List Std.U8) (i : Nat) : Prop := l[i]? = some 47#u8 ∧ l[i + 1]? = some 42#u8

/-- `i` から始まるブロックコメントの後が `e`: 最初の `*/` の後。 -/
def BlockComment (l : List Std.U8) (i e : Nat) : Prop :=
  OpensBlock l i ∧ ∃ k, i + 2 ≤ k ∧ EndMark l k ∧ e = k + 2 ∧ ∀ m, i + 2 ≤ m → m < k → ¬ EndMark l m

/-- `i` から `e` の手前までは、空白 1 つか、コメント 1 つ。 -/
def BlankStep (l : List Std.U8) (i e : Nat) : Prop :=
  (∃ b, l[i]? = some b ∧ IsSpace b ∧ e = i + 1) ∨ LineComment l i e ∨ BlockComment l i e

/-- `l` の `i` から `j` の手前までは、空白、行コメント、ブロックコメントの並び。 -/
inductive Blanks (l : List Std.U8) : Nat → Nat → Prop
  | nil (i : Nat) : Blanks l i i
  | step {i e j : Nat} (hs : BlankStep l i e) (h : Blanks l e j) : Blanks l i j

/-- `j` は、空白でもコメントの始まりでもない。 -/
def BlanksStop (l : List Std.U8) (j : Nat) : Prop :=
  (∀ b, l[j]? = some b → ¬ IsSpace b) ∧
    ¬ (l[j]? = some 47#u8 ∧ (l[j + 1]? = some 47#u8 ∨ l[j + 1]? = some 42#u8))

/-- `i` から `/*` が始まり、`*/` がない。 -/
def UnterminatedBlock (l : List Std.U8) (i : Nat) : Prop := OpensBlock l i ∧ ∀ k, i + 2 ≤ k → ¬ EndMark l k

theorem Blanks.snoc {l : List Std.U8} {i j k : Nat} (h : Blanks l i j) (h' : BlankStep l j k) : Blanks l i k := by
  induction h with
  | nil => exact .step h' (.nil _)
  | step hs _ ih => exact .step hs (ih h')

theorem LineComment.unique {l : List Std.U8} {i e f : Nat} (h : LineComment l i e) (h' : LineComment l i f) :
    e = f := by
  obtain ⟨_, _, he, hno, hend⟩ := h
  obtain ⟨_, _, hf, hno', hend'⟩ := h'
  have bound : ∀ x, l[x]? = some 10#u8 ∨ x = l.length → x ≤ l.length := by
    rintro x (hx | hx)
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp hx).1
    · exact Nat.le_of_eq hx
  have hbe := bound e hend
  have hbf := bound f hend'
  rcases Nat.lt_trichotomy e f with hlt | heq | hgt
  · rcases hend with h | h
    · exact absurd h (hno' e he hlt)
    · scalar_tac
  · exact heq
  · rcases hend' with h | h
    · exact absurd h (hno f hf hgt)
    · scalar_tac

theorem BlockComment.unique {l : List Std.U8} {i e f : Nat} (h : BlockComment l i e) (h' : BlockComment l i f) :
    e = f := by
  obtain ⟨_, k, hk, hm, rfl, hno⟩ := h
  obtain ⟨_, k', hk', hm', rfl, hno'⟩ := h'
  rcases Nat.lt_trichotomy k k' with hlt | heq | hgt
  · exact absurd hm (hno' k hk hlt)
  · rw [heq]
  · exact absurd hm' (hno k' hk' hgt)

private theorem not_space_slash : ¬ IsSpace 47#u8 := by
  unfold IsSpace
  simp

theorem BlankStep.unique {l : List Std.U8} {i e f : Nat} (h : BlankStep l i e) (h' : BlankStep l i f) : e = f := by
  have space_slash : ∀ b, l[i]? = some b → IsSpace b → l[i]? ≠ some 47#u8 := by
    intro b hb hs h
    obtain rfl := Option.some.inj (hb.symm.trans h)
    exact not_space_slash hs
  rcases h with ⟨b, hb, hs, rfl⟩ | h | h <;> rcases h' with ⟨c, hc, hs', rfl⟩ | h' | h'
  · rfl
  · exact absurd h'.1 (space_slash b hb hs)
  · exact absurd h'.1.1 (space_slash b hb hs)
  · exact absurd h.1 (space_slash c hc hs')
  · exact h.unique h'
  · exact absurd (h.2.1.symm.trans h'.1.2) (by simp)
  · exact absurd h.1.1 (space_slash c hc hs')
  · exact absurd (h.1.2.symm.trans h'.2.1) (by simp)
  · exact h.unique h'

theorem BlanksStop.stuck {l : List Std.U8} {j : Nat} (h : BlanksStop l j) (e : Nat) : ¬ BlankStep l j e := by
  rintro (⟨b, hb, hs, _⟩ | hc | hc)
  · exact h.1 b hb hs
  · exact h.2 ⟨hc.1, .inl hc.2.1⟩
  · exact h.2 ⟨hc.1.1, .inr hc.1.2⟩

theorem UnterminatedBlock.stuck {l : List Std.U8} {j : Nat} (h : UnterminatedBlock l j) (e : Nat) :
    ¬ BlankStep l j e := by
  rintro (⟨b, hb, hs, _⟩ | hc | ⟨_, k, hk, hm, _⟩)
  · obtain rfl := Option.some.inj (hb.symm.trans h.1.1)
    exact not_space_slash hs
  · exact absurd (hc.2.1.symm.trans h.1.2) (by simp)
  · exact h.2 k hk hm

/-- 空白とコメントを飛ばし終えた位置は 1 通りに決まる。 -/
theorem Blanks.unique {l : List Std.U8} {i j k : Nat} (h : Blanks l i j) (hj : ∀ e, ¬ BlankStep l j e)
    (h' : Blanks l i k) (hk : ∀ e, ¬ BlankStep l k e) : j = k := by
  induction h with
  | nil =>
    cases h' with
    | nil => rfl
    | step hs _ => exact absurd hs (hj _)
  | step hs _ ih =>
    cases h' with
    | nil => exact absurd hs (hk _)
    | step hs' h' =>
      obtain rfl := hs.unique hs'
      exact ih hj h'

@[step]
theorem is_space_spec (b : Std.U8) : is_space b ⦃ r => r = true ↔ IsSpace b ⦄ := by
  unfold is_space IsSpace
  split <;> simp only [WP.spec_ok, true_iff, Bool.false_eq_true, false_iff]
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr rfl))
  · rename_i h1 h2 h3 h4
    exact fun h => h.elim h1 (·.elim h2 (·.elim h3 h4))

/-! 非形式の筋: 不変条件は「`start` から `index` の手前までに改行がない」。 -/
@[step]
theorem line_comment_end_spec (source : Slice Std.U8) (start : Std.Usize) (hs : start.val ≤ source.length) :
    line_comment_end source start ⦃ r =>
      start.val ≤ r.val ∧ (∀ k, start.val ≤ k → k < r.val → source.val[k]? ≠ some 10#u8) ∧
        (source.val[r.val]? = some 10#u8 ∨ r.val = source.val.length) ⦄ := by
  unfold line_comment_end line_comment_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => source.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ i.val ≤ source.length ∧
      ∀ k, start.val ≤ k → k < i.val → source.val[k]? ≠ some 10#u8)
  · rintro i ⟨hsi, hi, hno⟩
    unfold line_comment_end_loop.body
    dsimp only
    split
    · step as ⟨ b, hb ⟩
      have hb' := getElem?_of_eq (by scalar_tac) hb
      split
      · rename_i hn
        subst hn
        simp only [WP.spec_ok]
        exact ⟨hsi, hno, .inl hb'⟩
      · rename_i hn
        step as ⟨ n, hn' ⟩
        refine ⟨by scalar_tac, by scalar_tac, fun k hk hkn => ?_, by scalar_tac⟩
        by_cases hki : k < i.val
        · exact hno k hk hki
        · obtain rfl : k = i.val := by scalar_tac
          rw [hb']
          simpa using hn
    · simp only [WP.spec_ok]
      exact ⟨hsi, hno, .inr (by scalar_tac)⟩
  · exact ⟨le_refl _, hs, fun k hk hk' => absurd hk' (Nat.not_lt.mpr hk)⟩

/-! 非形式の筋: 不変条件は「`start` から `index` の手前までに `*/` が始まらない」。 -/
@[step]
theorem block_comment_end_spec (source : Slice Std.U8) (start : Std.Usize) :
    block_comment_end source start ⦃ r =>
      match r with
      | some e => ∃ k, start.val ≤ k ∧ EndMark source.val k ∧ e.val = k + 2 ∧
          ∀ m, start.val ≤ m → m < k → ¬ EndMark source.val m
      | none => ∀ k, start.val ≤ k → ¬ EndMark source.val k ⦄ := by
  unfold block_comment_end block_comment_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => source.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ ∀ k, start.val ≤ k → k < i.val → ¬ EndMark source.val k)
  · rintro i ⟨hsi, hno⟩
    unfold block_comment_end_loop.body
    dsimp only
    have next : ¬ EndMark source.val i.val → ∀ k, start.val ≤ k → k < i.val + 1 → ¬ EndMark source.val k := by
      intro h k hk hki
      by_cases hlt : k < i.val
      · exact hno k hk hlt
      · obtain rfl : k = i.val := by scalar_tac
        exact h
    split
    · step as ⟨ b, hb ⟩
      have hb' := getElem?_of_eq (by scalar_tac) hb
      split
      · rename_i hstar
        subst hstar
        step as ⟨ n, hn ⟩
        split
        · step as ⟨ c, hc ⟩
          have hc' : source.val[i.val + 1]? = some c := by
            rw [← hn]
            exact getElem?_of_eq (by scalar_tac) hc
          split
          · rename_i hslash
            subst hslash
            step as ⟨ e, he ⟩
            exact ⟨i.val, hsi, ⟨hb', hc'⟩, he, hno⟩
          · rename_i hslash
            simp only [WP.spec_ok]
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hn]
            refine next fun h => hslash ?_
            exact Option.some.inj (hc'.symm.trans h.2)
        · simp only [WP.spec_ok]
          refine ⟨by scalar_tac, ?_, by scalar_tac⟩
          rw [hn]
          refine next fun h => ?_
          have := (List.getElem?_eq_some_iff.mp h.2).1
          scalar_tac
      · rename_i hstar
        step as ⟨ n, hn ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hn]
        exact next fun h => hstar (Option.some.inj (hb'.symm.trans h.1))
    · simp only [WP.spec_ok]
      intro k hk h
      by_cases hki : k < i.val
      · exact hno k hk hki h
      · have := (List.getElem?_eq_some_iff.mp h.1).1
        scalar_tac
  · exact ⟨le_refl _, fun k hk hk' => absurd hk' (Nat.not_lt.mpr hk)⟩

/-- `/` で始まるものを読んだ結果の意味。 -/
@[step]
theorem comment_spec (source : Slice Std.U8) (start : Std.Usize) (hs : source.val[start.val]? = some 47#u8) :
    comment source start ⦃ r =>
      match r with
      | .Absent => BlanksStop source.val start.val
      | .Closed e => LineComment source.val start.val e.val ∨ BlockComment source.val start.val e.val
      | .Unterminated => UnterminatedBlock source.val start.val ⦄ := by
  have hlt := (List.getElem?_eq_some_iff.mp hs).1
  have stop : source.val[start.val + 1]? ≠ some 47#u8 → source.val[start.val + 1]? ≠ some 42#u8 →
      BlanksStop source.val start.val := by
    intro h1 h2
    refine ⟨fun b hb => ?_, fun h => h.2.elim h1 h2⟩
    obtain rfl := Option.some.inj (hs.symm.trans hb)
    exact not_space_slash
  unfold comment
  step as ⟨ n, hn ⟩
  split
  · have hnone : source.val[start.val + 1]? = none := List.getElem?_eq_none (by scalar_tac)
    simp only [WP.spec_ok]
    exact stop (by simp [hnone]) (by simp [hnone])
  · step as ⟨ b, hb ⟩
    have hb' : source.val[start.val + 1]? = some b := by
      rw [← hn]
      exact getElem?_of_eq (by scalar_tac) hb
    split
    · step as ⟨ m, hm ⟩
      step as ⟨ e, h1, h2, h3 ⟩
      rw [hm] at h1 h2
      exact .inl ⟨hs, hb', h1, h2, h3⟩
    · step as ⟨ m, hm ⟩
      step as ⟨ o, ho ⟩
      split
      · rw [hm] at ho
        simp only [WP.spec_ok]
        exact ⟨⟨hs, hb'⟩, ho⟩
      · rw [hm] at ho
        simp only [WP.spec_ok]
        exact .inr ⟨⟨hs, hb'⟩, ho⟩
    · rename_i h1 h2
      simp only [WP.spec_ok]
      exact stop (fun h => h1 (Option.some.inj (hb'.symm.trans h))) fun h => h2 (Option.some.inj (hb'.symm.trans h))

/-- コメントは、少なくとも `//` か `/*` の 2 バイト進み、入力の終わりを超えない。 -/
private theorem comment_advances {l : List Std.U8} {i e : Nat} (h : LineComment l i e ∨ BlockComment l i e) :
    i + 2 ≤ e ∧ e ≤ l.length := by
  rcases h with ⟨_, _, he, _, hend⟩ | ⟨_, k, hk, hm, rfl, _⟩
  · refine ⟨he, ?_⟩
    rcases hend with h | h
    · exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1
    · exact Nat.le_of_eq h
  · have := (List.getElem?_eq_some_iff.mp hm.2).1
    constructor <;> scalar_tac

/-- `skip_blank` の結果の意味。 -/
def IsBlank (l : List Std.U8) (start : Nat) : Blank → Prop
  | .End e => Blanks l start e.val ∧ BlanksStop l e.val
  | .UnterminatedComment s => Blanks l start s.val ∧ UnterminatedBlock l s.val

/-! 非形式の筋: 不変条件は「`start` から `index` の手前までが空白とコメントの並び」。1 周ごとに、空白 1 つか、
コメント 1 つを足す。 -/
-- [lean->req~attractor-dot-comments~1]
/-- `skip_blank` は panic せず、結果は `IsBlank` のとおりになる。 -/
@[step]
theorem skip_blank_spec (source : Slice Std.U8) (start : Std.Usize) :
    skip_blank source start ⦃ r => IsBlank source.val start.val r ⦄ := by
  unfold skip_blank skip_blank_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => source.length - i.val)
    (fun (i : Std.Usize) => Blanks source.val start.val i.val)
  · intro i hinv
    unfold skip_blank_loop.body
    dsimp only
    split
    · step as ⟨ b, hb ⟩
      have hb' := getElem?_of_eq (by scalar_tac) hb
      step as ⟨ s, hs ⟩
      split
      · rename_i ht
        step as ⟨ n, hn ⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hn]
        exact hinv.snoc (.inl ⟨b, hb', hs.mp ht, rfl⟩)
      · rename_i hf
        split
        · rename_i hslash
          subst hslash
          step as ⟨ c, hc ⟩
          split
          · simp only [WP.spec_ok]
            exact ⟨hinv, hc⟩
          · have hadv := comment_advances hc
            simp only [WP.spec_ok]
            exact ⟨hinv.snoc (.inr hc), by scalar_tac⟩
          · simp only [WP.spec_ok]
            exact ⟨hinv, hc⟩
        · rename_i hslash
          simp only [WP.spec_ok]
          refine ⟨hinv, fun c hc hsp => ?_, fun h => ?_⟩
          · obtain rfl := Option.some.inj (hb'.symm.trans hc)
            exact hf (hs.mpr hsp)
          · exact hslash (Option.some.inj (hb'.symm.trans h.1))
    · have hnone : source.val[i.val]? = none := List.getElem?_eq_none (by scalar_tac)
      simp only [WP.spec_ok]
      exact ⟨hinv, fun c hc => by simp [hnone] at hc, fun h => by simp [hnone] at h⟩
  · exact .nil _

/-- `/*/` は閉じていない。`/` の後の `*/` は、始まりの `*` を使い回さない。 -/
theorem slash_star_slash_is_unterminated : UnterminatedBlock [47#u8, 42#u8, 47#u8] 0 := by
  refine ⟨⟨rfl, rfl⟩, fun k hk h => ?_⟩
  have := (List.getElem?_eq_some_iff.mp h.2).1
  simp only [List.length_cons, List.length_nil] at this
  scalar_tac

end fraktory_dot
