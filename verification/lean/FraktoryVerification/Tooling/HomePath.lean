import FraktoryVerification.Generated.FraktoryToolDecision
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-tool-decision/src/home_path` の証明

手元のホームのパスの判断が、macOS、Linux、Windows のホームのパスのうち、一覧に無い名前のものを必ず見つけ、
それ以外の行を見つけないことを示す。文字列の構文の規則なので、対応する Quint のモデルは無い。
-/

namespace fraktory_tool_decision.HomePath

open home_path.decide

def Letter (b : Nat) : Prop := (65 ≤ b ∧ b ≤ 90) ∨ (97 ≤ b ∧ b ≤ 122)

def Alphanumeric (b : Nat) : Prop := Letter b ∨ (48 ≤ b ∧ b ≤ 57)

/-- `/` の直前にあると、別のパスの続きとみなすバイト。英数字と `_`、`-`、`.`。 -/
def PathWord (b : Nat) : Prop := Alphanumeric b ∨ b = 95 ∨ b = 45 ∨ b = 46

/-- `/` と `\`。 -/
def Separator (b : Nat) : Prop := b = 47 ∨ b = 92

/-- `( ) [ ] { } < >`。 -/
def Bracket (b : Nat) : Prop :=
  b = 40 ∨ b = 41 ∨ b = 91 ∨ b = 93 ∨ b = 123 ∨ b = 125 ∨ b = 60 ∨ b = 62

/-- 引用符、`` ` ``、`,`、`;`、`:`、`|`、DEL。 -/
def Punctuation (b : Nat) : Prop :=
  b = 34 ∨ b = 39 ∨ b = 96 ∨ b = 44 ∨ b = 59 ∨ b = 58 ∨ b = 124 ∨ b = 127

/-- 利用者名に入らないバイト。空白と制御文字も入る。 -/
def EndsName (b : Nat) : Prop := b ≤ 32 ∨ Separator b ∨ Bracket b ∨ Punctuation b

/-- `l` の `i` の位置にバイトがあり、`P` を満たす。 -/
def At (l : List Std.U8) (i : Nat) (P : Nat → Prop) : Prop := ∃ h : i < l.length, P l[i].val

/-- `i` の直前にバイトがあり、`P` を満たす。 -/
def Before (l : List Std.U8) (i : Nat) (P : Nat → Prop) : Prop := 0 < i ∧ At l (i - 1) P

/-- `l` の `s` の位置に `word` がある。 -/
def WordAt (l : List Std.U8) (s : Nat) (word : List Std.U8) : Prop :=
  s + word.length ≤ l.length ∧
  ∀ j (hj : j < word.length) (h : s + j < l.length), l[s + j] = word[j]

/-- `a` から1つ以上の区切りが続き、`p` で終わる。 -/
def Segment (l : List Std.U8) (a p : Nat) : Prop :=
  a < p ∧ p ≤ l.length ∧ (∀ j, a ≤ j → j < p → At l j Separator) ∧ ¬ At l p Separator

def usersDir : List Std.U8 := [85#u8, 115#u8, 101#u8, 114#u8, 115#u8] -- Users

def homeDir : List Std.U8 := [104#u8, 111#u8, 109#u8, 101#u8] -- home

/-- Windows の `Users` の書き方。 -/
def windowsDirs : List (List Std.U8) := [
  usersDir,
  [117#u8, 115#u8, 101#u8, 114#u8, 115#u8], -- users
  [85#u8, 83#u8, 69#u8, 82#u8, 83#u8]] -- USERS

/-- `i` から `/<dir>/` が始まり、利用者名の位置が `p` である。 -/
def UnixHome (l dir : List Std.U8) (i p : Nat) : Prop :=
  At l i (· = 47) ∧ ¬ Before l i PathWord ∧ WordAt l (i + 1) dir ∧ Segment l (i + 1 + dir.length) p

/-- `i` から `<drive>:\Users\` か `<drive>:/Users/` が始まり、利用者名の位置が `p` である。 -/
def WindowsHome (l : List Std.U8) (i p : Nat) : Prop :=
  At l i Letter ∧ ¬ Before l i Alphanumeric ∧ WordAt l (i + 1) [58#u8] ∧
  ∃ u, Segment l (i + 2) u ∧ (∃ w ∈ windowsDirs, WordAt l u w) ∧ Segment l (u + 5) p

/-- `i` から macOS、Linux、Windows のどれかのホームのパスが始まり、利用者名の位置が `p` である。 -/
def HomeAt (l : List Std.U8) (i p : Nat) : Prop :=
  UnixHome l usersDir i p ∨ UnixHome l homeDir i p ∨ WindowsHome l i p

/-- 許可する名前の一覧。 -/
def allowedNames : List (List Std.U8) := [
  [60#u8, 117#u8, 115#u8, 101#u8, 114#u8, 62#u8], -- <user>
  [117#u8, 115#u8, 101#u8, 114#u8], -- user
  [117#u8, 115#u8, 101#u8, 114#u8, 110#u8, 97#u8, 109#u8, 101#u8], -- username
  [101#u8, 120#u8, 97#u8, 109#u8, 112#u8, 108#u8, 101#u8], -- example
  [114#u8, 117#u8, 110#u8, 110#u8, 101#u8, 114#u8], -- runner
  [114#u8, 117#u8, 110#u8, 110#u8, 101#u8, 114#u8, 97#u8, 100#u8, 109#u8, 105#u8, 110#u8]] -- runneradmin

/-- `s` の位置の名前が、ちょうど `word` である。 -/
def IsName (l : List Std.U8) (s : Nat) (word : List Std.U8) : Prop :=
  WordAt l s word ∧ ∀ h : s + word.length < l.length, EndsName l[s + word.length].val

def AllowedName (l : List Std.U8) (p : Nat) : Prop := ∃ w ∈ allowedNames, IsName l p w

/-- `p` から名前が始まり、一覧に無い。`<` は名前の始まりとみなす。 -/
def PrivateName (l : List Std.U8) (p : Nat) : Prop :=
  At l p (fun b => b = 60 ∨ ¬ EndsName b) ∧ ¬ AllowedName l p

theorem at_iff {l : List Std.U8} {i : Nat} (h : i < l.length) (P : Nat → Prop) : At l i P ↔ P l[i].val :=
  ⟨fun ⟨_, hp⟩ => hp, fun hp => ⟨h, hp⟩⟩

/-- 区切りの終わりは1つに決まる。 -/
theorem Segment.unique {l : List Std.U8} {a p q : Nat} (hp : Segment l a p) (hq : Segment l a q) : p = q := by
  obtain ⟨h1, _, h3, h4⟩ := hp
  obtain ⟨k1, _, k3, k4⟩ := hq
  rcases Nat.lt_trichotomy p q with h | h | h
  · exact absurd (k3 p (by omega) h) h4
  · exact h
  · exact absurd (h3 q (by omega) h) k4

@[step]
theorem is_letter_spec (b : Std.U8) : is_letter b ⦃ r => r = true ↔ Letter b.val ⦄ := by
  unfold is_letter Letter
  split_ifs <;> simp only [WP.spec_ok, decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;> scalar_tac

@[step]
theorem is_alphanumeric_spec (b : Std.U8) : is_alphanumeric b ⦃ r => r = true ↔ Alphanumeric b.val ⦄ := by
  unfold is_alphanumeric Alphanumeric
  step as ⟨ r, hr ⟩
  split_ifs <;> simp only [WP.spec_ok, decide_eq_true_eq, Bool.false_eq_true, true_iff, false_iff] <;>
    simp_all

theorem byte_eq (b c : Std.U8) : b = c ↔ b.val = c.val :=
  ⟨fun h => h ▸ rfl, UScalar.eq_of_val_eq⟩

@[step]
theorem is_path_word_spec (b : Std.U8) : is_path_word b ⦃ r => r = true ↔ PathWord b.val ⦄ := by
  unfold is_path_word PathWord
  step as ⟨ r, hr ⟩
  split_ifs <;> simp_all [byte_eq]

@[step]
theorem is_separator_spec (b : Std.U8) : is_separator b ⦃ r => r = true ↔ Separator b.val ⦄ := by
  unfold is_separator Separator
  split_ifs <;> simp_all [byte_eq]

@[step]
theorem is_bracket_spec (b : Std.U8) : is_bracket b ⦃ r => r = true ↔ Bracket b.val ⦄ := by
  unfold is_bracket Bracket
  split_ifs <;> simp_all [byte_eq]

@[step]
theorem is_punctuation_spec (b : Std.U8) : is_punctuation b ⦃ r => r = true ↔ Punctuation b.val ⦄ := by
  unfold is_punctuation Punctuation
  split_ifs <;> simp_all [byte_eq]

@[step]
theorem ends_name_spec (b : Std.U8) : ends_name b ⦃ r => r = true ↔ EndsName b.val ⦄ := by
  unfold ends_name EndsName
  split
  · simp only [WP.spec_ok, true_iff]
    exact Or.inl (by scalar_tac)
  · have h32 : ¬ b.val ≤ 32 := by scalar_tac
    step as ⟨ r, hr ⟩
    split
    · simp_all
    · step as ⟨ r1, hr1 ⟩
      split
      · simp_all
      · step as ⟨ r2, hr2 ⟩
        simp_all

@[step]
theorem word_at_loop_spec (line : Slice Std.U8) (start : Std.Usize) (word : Slice Std.U8)
    (hb : start.val + word.length ≤ line.length) :
    word_at_loop line start word 0#usize ⦃ b => b = true ↔ WordAt line.val start.val word.val ⦄ := by
  unfold word_at_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => word.length - i.val)
    (fun (i : Std.Usize) => i.val ≤ word.length ∧
      ∀ j (hj : j < word.val.length) (h : start.val + j < line.val.length), j < i.val →
        line.val[start.val + j] = word.val[j])
  · rintro i ⟨hi, hpre⟩
    unfold word_at_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < word.length := by scalar_tac
      step as ⟨ p, hp ⟩
      step as ⟨ x, hx ⟩
      step as ⟨ w, hw ⟩
      have hx' : x = line.val[start.val + i.val]'(by scalar_tac) := by simp only [hx, hp]
      split
      · rename_i hne
        simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro ⟨_, hall⟩
        have h := hall i.val hlt' (by scalar_tac)
        rw [← hx', ← hw] at h
        exact absurd h (by simpa using hne)
      · rename_i heq
        have heq' : x = w := UScalar.eq_of_val_eq (by simpa using heq)
        step as ⟨ n, hn ⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        intro j hj h hjn
        by_cases hji : j < i.val
        · exact hpre j hj h hji
        · have : j = i.val := by scalar_tac
          subst this
          rw [← hx', ← hw, heq']
    · simp only [WP.spec_ok, true_iff]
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
theorem separators_end_loop_spec (line : Slice Std.U8) (start : Std.Usize) :
    separators_end_loop line start ⦃ e => start.val ≤ e.val ∧ (start.val < e.val → e.val ≤ line.length) ∧
      (∀ j, start.val ≤ j → j < e.val → At line.val j Separator) ∧ ¬ At line.val e.val Separator ⦄ := by
  unfold separators_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => line.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ (start.val < i.val → i.val ≤ line.length) ∧
      ∀ j, start.val ≤ j → j < i.val → At line.val j Separator)
  · rintro i ⟨hi, hle, hpre⟩
    unfold separators_end_loop.body
    dsimp only
    split
    · have hlt : i.val < line.val.length := by scalar_tac
      step as ⟨ x, hx ⟩
      step as ⟨ b, hb ⟩
      rw [hx, ← at_iff hlt Separator] at hb
      split
      · rename_i ht
        step as ⟨ n, hn ⟩
        refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
        intro j h1 h2
        by_cases hji : j < i.val
        · exact hpre j h1 hji
        · have : j = i.val := by scalar_tac
          exact this ▸ hb.mp ht
      · rename_i hf
        simp only [WP.spec_ok]
        exact ⟨hi, hle, hpre, fun h => hf (hb.mpr h)⟩
    · simp only [WP.spec_ok]
      exact ⟨hi, hle, hpre, fun ⟨h, _⟩ => by scalar_tac⟩
  · exact ⟨by simp, by simp, fun j h1 h2 => absurd h1 (by scalar_tac)⟩

/-- 区切りの後の位置を返すことと、そこで区切りが終わることは同値。 -/
@[step]
theorem next_segment_spec (line : Slice Std.U8) (a : Std.Usize) :
    next_segment line a ⦃ r => ∀ p, r.map (·.val) = some p ↔ Segment line.val a.val p ⦄ := by
  unfold next_segment separators_end
  step as ⟨ e, h1, h2, h3, h4 ⟩
  split
  · rename_i he
    simp only [WP.spec_ok]
    intro p
    simp only [Option.map_none, reduceCtorEq, false_iff]
    rintro ⟨k1, _, k3, _⟩
    exact h4 (he ▸ k3 a.val (Nat.le_refl _) k1)
  · rename_i he
    have hlt : a.val < e.val := by scalar_tac
    have hs : Segment line.val a.val e.val := ⟨hlt, h2 hlt, h3, h4⟩
    simp only [WP.spec_ok]
    intro p
    simp only [Option.map_some, Option.some.injEq]
    exact ⟨fun h => h ▸ hs, fun h => hs.unique h⟩

@[step]
theorem continues_path_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    continues_path line i ⦃ b => b = true ↔ Before line.val i.val PathWord ⦄ := by
  unfold continues_path Before
  split
  · step as ⟨ k, hk ⟩
    step as ⟨ x, hx ⟩
    step as ⟨ b, hb ⟩
    have hpos : 0 < i.val := by scalar_tac
    have hlt : i.val - 1 < line.val.length := by scalar_tac
    have hx' : x = line.val[i.val - 1] := by simp only [hx, hk]
    rw [hb, hx', at_iff hlt]
    exact ⟨fun h => ⟨hpos, h⟩, fun h => h.2⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    scalar_tac

@[step]
theorem continues_word_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    continues_word line i ⦃ b => b = true ↔ Before line.val i.val Alphanumeric ⦄ := by
  unfold continues_word Before
  split
  · step as ⟨ k, hk ⟩
    step as ⟨ x, hx ⟩
    step as ⟨ b, hb ⟩
    have hpos : 0 < i.val := by scalar_tac
    have hlt : i.val - 1 < line.val.length := by scalar_tac
    have hx' : x = line.val[i.val - 1] := by simp only [hx, hk]
    rw [hb, hx', at_iff hlt]
    exact ⟨fun h => ⟨hpos, h⟩, fun h => h.2⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨h, _⟩
    scalar_tac

/-- 同じ位置に `Users` と `home` は両方は無い。 -/
theorem not_users_and_home {l : List Std.U8} {s : Nat} (h1 : WordAt l s usersDir) : ¬ WordAt l s homeDir := by
  rintro ⟨hl, h2⟩
  simp only [homeDir, List.length_cons, List.length_nil] at hl
  have a := h1.2 0 (by simp [usersDir]) (by omega)
  have b := h2 0 (by simp [homeDir]) (by omega)
  rw [a] at b
  simp [usersDir, homeDir] at b

/-- macOS と Linux のホームのパスの、利用者名の位置を返す。 -/
@[step]
theorem unix_user_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    unix_user line i ⦃ r => ∀ p, r.map (·.val) = some p ↔
      UnixHome line.val usersDir i.val p ∨ UnixHome line.val homeDir i.val p ⦄ := by
  unfold unix_user UnixHome
  have hi' : i.val < line.val.length := hi
  step as ⟨ x, hx ⟩
  split
  · rename_i hne
    simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    have hn : ¬ At line.val i.val (· = 47) := by
      rw [at_iff hi', ← hx]
      exact fun h => absurd ((byte_eq x 47#u8).mpr h) (by simpa using hne)
    exact fun p h => h.elim (fun h => hn h.1) (fun h => hn h.1)
  · rename_i heq
    have h47 : At line.val i.val (· = 47) := by
      rw [at_iff hi', ← hx]
      simpa using heq
    step as ⟨ b, hb ⟩
    split
    · rename_i ht
      simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
      exact fun p h => h.elim (fun h => h.2.1 (hb.mp ht)) (fun h => h.2.1 (hb.mp ht))
    · rename_i hf
      have hbd : ¬ Before line.val i.val PathWord := fun h => hf (hb.mpr h)
      step as ⟨ i1, hi1 ⟩
      step as ⟨ s, hs ⟩
      have hs' : s.val = usersDir := by simp [hs, usersDir, Array.to_slice, Array.make]
      step as ⟨ b1, hb1 ⟩
      rw [hs', hi1] at hb1
      split
      · rename_i ht1
        have hw := hb1.mp ht1
        have hlen := hw.1
        simp only [usersDir, List.length_cons, List.length_nil] at hlen
        step as ⟨ i2, hi2 ⟩
        step as ⟨ r, hr ⟩
        rename_i p
        rw [hr p, hi2]
        constructor
        · exact fun h => Or.inl ⟨h47, hbd, hw, h⟩
        · rintro (h | h)
          · exact h.2.2.2
          · exact absurd h.2.2.1 (not_users_and_home hw)
      · rename_i hf1
        have hnw : ¬ WordAt line.val (i.val + 1) usersDir := fun h => hf1 (hb1.mpr h)
        step as ⟨ s1, hs1 ⟩
        have hs1' : s1.val = homeDir := by simp [hs1, homeDir, Array.to_slice, Array.make]
        step as ⟨ b2, hb2 ⟩
        rw [hs1', hi1] at hb2
        split
        · rename_i ht2
          have hw := hb2.mp ht2
          have hlen := hw.1
          simp only [homeDir, List.length_cons, List.length_nil] at hlen
          step as ⟨ i2, hi2 ⟩
          step as ⟨ r, hr ⟩
          rename_i p
          rw [hr p, hi2]
          constructor
          · exact fun h => Or.inr ⟨h47, hbd, hw, h⟩
          · rintro (h | h)
            · exact absurd h.2.2.1 hnw
            · exact h.2.2.2
        · rename_i hf2
          simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
          exact fun p h => h.elim (fun h => hnw h.2.2.1) (fun h => hf2 (hb2.mpr h.2.2.1))

@[step]
theorem is_windows_users_spec (line : Slice Std.U8) (a : Std.Usize) :
    is_windows_users line a ⦃ b => b = true ↔ ∃ w ∈ windowsDirs, WordAt line.val a.val w ⦄ := by
  unfold is_windows_users
  step* <;> simp_all [windowsDirs, usersDir, Array.to_slice, Array.make]

/-- Windows のホームのパスの、利用者名の位置を返す。 -/
@[step]
theorem windows_user_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    windows_user line i ⦃ r => ∀ p, r.map (·.val) = some p ↔ WindowsHome line.val i.val p ⦄ := by
  unfold windows_user WindowsHome
  have hi' : i.val < line.val.length := hi
  step as ⟨ x, hx ⟩
  step as ⟨ b, hb ⟩
  rw [hx, ← at_iff hi' Letter] at hb
  split
  · rename_i ht
    step as ⟨ b1, hb1 ⟩
    split
    · rename_i ht1
      simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
      exact fun p h => h.2.1 (hb1.mp ht1)
    · rename_i hf1
      step as ⟨ i1, hi1 ⟩
      step as ⟨ s, hs ⟩
      have hs' : s.val = [58#u8] := by simp [hs, Array.to_slice, Array.make]
      step as ⟨ b2, hb2 ⟩
      rw [hs', hi1] at hb2
      split
      · rename_i ht2
        have hw := hb2.mp ht2
        have hlen := hw.1
        simp only [List.length_cons, List.length_nil] at hlen
        step as ⟨ i2, hi2 ⟩
        step as ⟨ o, ho ⟩
        rw [hi2] at ho
        cases o with
        | none =>
          simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
          rintro p ⟨_, _, _, u, hu, _⟩
          exact absurd ((ho u).mpr hu) (by simp)
        | some u =>
          have hu := (ho u.val).mp rfl
          dsimp only
          step as ⟨ b3, hb3 ⟩
          split
          · rename_i ht3
            obtain ⟨w, hwm, hww⟩ := hb3.mp ht3
            have h5 : w.length = 5 := by
              simp only [windowsDirs, usersDir, List.mem_cons, List.not_mem_nil, or_false] at hwm
              rcases hwm with rfl | rfl | rfl <;> rfl
            have hl5 := hww.1
            step as ⟨ i3, hi3 ⟩
            step as ⟨ r, hr ⟩
            rename_i p
            rw [hr p, hi3]
            constructor
            · exact fun h => ⟨hb.mp ht, fun h => hf1 (hb1.mpr h), hw, u.val, hu, ⟨w, hwm, hww⟩, h⟩
            · rintro ⟨_, _, _, v, hv, _, h⟩
              exact hu.unique hv ▸ h
          · rename_i hf3
            simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
            rintro p ⟨_, _, _, v, hv, h, _⟩
            exact hf3 (hb3.mpr (hu.unique hv ▸ h))
      · rename_i hf2
        simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
        exact fun p h => hf2 (hb2.mpr h.2.2.1)
  · rename_i hf
    simp only [WP.spec_ok, Option.map_none, reduceCtorEq, false_iff]
    exact fun p h => hf (hb.mpr h.1)

@[step]
theorem is_name_spec (line : Slice Std.U8) (s : Std.Usize) (word : Slice Std.U8) :
    is_name line s word ⦃ b => b = true ↔ IsName line.val s.val word.val ⦄ := by
  unfold is_name IsName
  step as ⟨ b, hb ⟩
  split
  · rename_i ht
    have hw := hb.mp ht
    have hlen := hw.1
    step as ⟨ e, he ⟩
    have he' : e.val = s.val + word.val.length := by scalar_tac
    split
    · simp only [WP.spec_ok, true_iff]
      exact ⟨hw, fun h => absurd h (by scalar_tac)⟩
    · step as ⟨ x, hx ⟩
      step as ⟨ r, hr ⟩
      have hx' : x = line.val[s.val + word.val.length]'(by scalar_tac) := by simp only [hx, he']
      rw [hr, hx']
      exact ⟨fun h => ⟨hw, fun _ => h⟩, fun h => h.2 (by scalar_tac)⟩
  · rename_i hf
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    exact fun h => hf (hb.mpr h.1)

/-- 許可した名前とみなすのは、一覧の名前とちょうど同じときだけ。 -/
@[step]
theorem is_allowed_name_iff (line : Slice Std.U8) (s : Std.Usize) :
    is_allowed_name line s ⦃ b => b = true ↔ AllowedName line.val s.val ⦄ := by
  unfold is_allowed_name AllowedName
  step* <;> simp_all [allowedNames, Array.to_slice, Array.make]

@[step]
theorem is_private_name_spec (line : Slice Std.U8) (s : Std.Usize) :
    is_private_name line s ⦃ b => b = true ↔ PrivateName line.val s.val ⦄ := by
  unfold is_private_name PrivateName
  dsimp only
  split
  · have hlt : s.val < line.val.length := by scalar_tac
    step as ⟨ x, hx ⟩
    rw [at_iff hlt, ← hx]
    split
    · rename_i h60
      step as ⟨ b, hb ⟩
      simp [← hb, h60]
    · rename_i h60
      rw [byte_eq] at h60
      step as ⟨ e, he ⟩
      split
      · simp_all
      · step as ⟨ b, hb ⟩
        have hn : (b = false) ↔ ¬ AllowedName line.val s.val := by rw [← hb, Bool.not_eq_true]
        simp_all
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨⟨h, _⟩, _⟩
    scalar_tac

@[step]
theorem exposed_at_spec (line : Slice Std.U8) (i : Std.Usize) (hi : i.val < line.length) :
    exposed_at line i ⦃ b => b = true ↔ ∃ p, HomeAt line.val i.val p ∧ PrivateName line.val p ⦄ := by
  unfold exposed_at HomeAt
  step as ⟨ o, ho ⟩
  cases o with
  | none =>
    have hno : ∀ p, ¬ (UnixHome line.val usersDir i.val p ∨ UnixHome line.val homeDir i.val p) :=
      fun p h => absurd ((ho p).mpr h) (by simp)
    dsimp only
    step as ⟨ o1, ho1 ⟩
    cases o1 with
    | none =>
      simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨p, h | h | h, _⟩
      · exact hno p (Or.inl h)
      · exact hno p (Or.inr h)
      · exact absurd ((ho1 p).mpr h) (by simp)
    | some q =>
      dsimp only
      step as ⟨ b, hb ⟩
      rw [hb]
      constructor
      · exact fun h => ⟨q.val, Or.inr (Or.inr ((ho1 q.val).mp rfl)), h⟩
      · rintro ⟨p, h | h | h, hp⟩
        · exact absurd (Or.inl h) (hno p)
        · exact absurd (Or.inr h) (hno p)
        · have := (ho1 p).mpr h
          simp only [Option.map_some, Option.some.injEq] at this
          exact this ▸ hp
  | some q =>
    have hq := (ho q.val).mp rfl
    have h47 : At line.val i.val (· = 47) := hq.elim (·.1) (·.1)
    dsimp only
    step as ⟨ b, hb ⟩
    rw [hb]
    have key : ∀ p, (UnixHome line.val usersDir i.val p ∨ UnixHome line.val homeDir i.val p) → q.val = p := by
      intro p h
      simpa using (ho p).mpr h
    constructor
    · exact fun h => ⟨q.val, hq.elim Or.inl (fun h => Or.inr (Or.inl h)), h⟩
    · rintro ⟨p, h | h | h, hp⟩
      · exact key p (Or.inl h) ▸ hp
      · exact key p (Or.inr h) ▸ hp
      · obtain ⟨_, h1⟩ := h47
        obtain ⟨⟨_, h2⟩, _⟩ := h
        unfold Letter at h2
        omega

/-- 健全性と完全性。行を見つけるのは、3種類の OS のどれかのホームのパスがあり、その名前が一覧に無いときだけ。
どのバイト列でも panic しない。 -/
@[step]
theorem exposes_home_iff (line : Slice Std.U8) :
    exposes_home line ⦃ b => b = true ↔ ∃ i p, HomeAt line.val i p ∧ PrivateName line.val p ⦄ := by
  unfold exposes_home exposes_home_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => line.length - i.val)
    (fun (i : Std.Usize) => ∀ s, s < i.val → ¬ ∃ p, HomeAt line.val s p ∧ PrivateName line.val p)
  · intro i hpre
    unfold exposes_home_loop.body
    dsimp only
    split
    · step as ⟨ b, hb ⟩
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
      rintro ⟨s, p, h, hp⟩
      have hs : s < line.val.length := by
        rcases h with h | h | h <;> exact h.1.1
      exact hpre s (by scalar_tac) ⟨p, h, hp⟩
  · intro s hs
    exact absurd hs (by simp)

/-- 許可した名前のホームのパスしか無い行は通る。 -/
theorem allowed_names_pass (line : Slice Std.U8)
    (h : ∀ i p, HomeAt line.val i p → AllowedName line.val p) : exposes_home line ⦃ b => b = false ⦄ := by
  step as ⟨ b, hb ⟩
  rw [← Bool.not_eq_true, hb]
  rintro ⟨i, p, h1, h2⟩
  exact h2.2 (h i p h1)

theorem at_split {l a r : List Std.U8} {b : Std.U8} {n : Nat} {P : Nat → Prop}
    (hl : l = a ++ b :: r) (hn : n = a.length) (hp : P b.val) : At l n P := by
  subst hl hn
  exact ⟨by simp, by simpa using hp⟩

theorem word_at_split {l a w r : List Std.U8} {n : Nat} (hl : l = a ++ (w ++ r)) (hn : n = a.length) :
    WordAt l n w := by
  subst hl hn
  refine ⟨by simp, fun j hj h => ?_⟩
  simp [List.getElem_append_right, List.getElem_append_left hj]

theorem not_before_split {l a r : List Std.U8} {n : Nat} {P : Nat → Prop} (hl : l = a ++ r) (hn : n = a.length)
    (hp : ∀ b ∈ a.getLast?, ¬ P b.val) : ¬ Before l n P := by
  subst hl hn
  rintro ⟨h0, h1, h2⟩
  have hlt : a.length - 1 < a.length := by omega
  rw [List.getElem_append_left hlt] at h2
  refine hp a[a.length - 1] ?_ h2
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  rfl

/-- 区切り1つの直後に、区切りでないバイトが続く。 -/
theorem segment_split {l a r : List Std.U8} {s b : Std.U8} {n p : Nat} (hl : l = a ++ s :: b :: r)
    (hn : n = a.length) (hp : p = a.length + 1) (hs : Separator s.val) (hb : ¬ Separator b.val) :
    Segment l n p := by
  subst hn hp
  refine ⟨by omega, by simp [hl], fun j h1 h2 => ?_, ?_⟩
  · exact at_split hl (by omega) hs
  · rintro ⟨h1, h2⟩
    subst hl
    simp [List.getElem_append_right] at h2
    exact hb h2

/-- 許可した名前は、`<` で始まるか、名前の途中で終わらない。 -/
theorem allowed_bytes : ∀ w ∈ allowedNames, (∃ r, w = 60#u8 :: r) ∨ ∀ b ∈ w, ¬ EndsName b.val := by
  intro w hw
  simp only [allowedNames, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨_, rfl⟩
  all_goals
    right
    simp [EndsName, Separator, Bracket, Punctuation]

/-- 一覧に無く、名前を終えるバイトを含まない名前は、直後で名前が終わるなら `PrivateName` である。 -/
theorem private_split {l a user after : List Std.U8} {n : Nat} (hl : l = a ++ (user ++ after)) (hn : n = a.length)
    (hne : user ≠ []) (hname : ∀ b ∈ user, ¬ EndsName b.val) (hafter : ∀ b ∈ after.head?, EndsName b.val)
    (hlist : user ∉ allowedNames) : PrivateName l n := by
  subst hl hn
  have hpos : 0 < user.length := List.length_pos_iff.mpr hne
  have hat : ∀ j (h : j < user.length) (h' : a.length + j < (a ++ (user ++ after)).length),
      (a ++ (user ++ after))[a.length + j] = user[j] := by
    intro j h h'
    simp [List.getElem_append_right, List.getElem_append_left h]
  refine ⟨⟨by simp; omega, Or.inr ?_⟩, ?_⟩
  · have := hat 0 hpos (by simp; omega)
    simp only [Nat.add_zero] at this
    rw [this]
    exact hname _ (List.getElem_mem _)
  · rintro ⟨w, hw, ⟨hlen, hword⟩, hend⟩
    simp only [List.length_append] at hlen
    have hclean : ∀ b ∈ w, ¬ EndsName b.val := by
      rcases allowed_bytes w hw with ⟨r, rfl⟩ | h
      · have h0 := hword 0 (by simp) (by simp; omega)
        rw [hat 0 hpos (by simp; omega)] at h0
        have h1 := hname _ (List.getElem_mem hpos)
        rw [h0] at h1
        exact absurd (by simp [EndsName, Bracket]) h1
      · exact h
    have heq : w.length = user.length := by
      rcases Nat.lt_trichotomy w.length user.length with h | h | h
      · have h1 := hend (by simp; omega)
        rw [hat w.length h (by simp; omega)] at h1
        exact absurd h1 (hname _ (List.getElem_mem h))
      · exact h
      · have h1 := hword user.length h (by simp; omega)
        cases after with
        | nil => simp at hlen; omega
        | cons c r =>
          simp [List.getElem_append_right] at h1
          exact absurd (h1 ▸ hafter c (by simp)) (hclean _ (List.getElem_mem h))
    refine hlist ((List.ext_getElem heq fun j h1 h2 => ?_) ▸ hw)
    rw [← hword j h1 (by simp; omega), hat j h2 (by simp; omega)]

/-- 名前の最初のバイトは区切りではない。 -/
theorem name_cons {user : List Std.U8} (hne : user ≠ []) (hname : ∀ b ∈ user, ¬ EndsName b.val) :
    ∃ c r, user = c :: r ∧ ¬ Separator c.val := by
  cases user with
  | nil => exact absurd rfl hne
  | cons c r => exact ⟨c, r, rfl, fun h => hname c (by simp) (Or.inr (Or.inl h))⟩

theorem unix_home_is_found (dir : List Std.U8) (hdir : dir = usersDir ∨ dir = homeDir) (line : Slice Std.U8)
    (before user after : List Std.U8) (hline : line.val = before ++ (47#u8 :: dir ++ 47#u8 :: (user ++ after)))
    (hbefore : ∀ b ∈ before.getLast?, ¬ PathWord b.val) (hne : user ≠ []) (hname : ∀ b ∈ user, ¬ EndsName b.val)
    (hafter : ∀ b ∈ after.head?, EndsName b.val) (hlist : user ∉ allowedNames) :
    exposes_home line ⦃ b => b = true ⦄ := by
  step as ⟨ b, hb ⟩
  rw [hb]
  obtain ⟨c, r, hc, hsep⟩ := name_cons hne hname
  have hhome : UnixHome line.val dir before.length (before.length + 1 + dir.length + 1) :=
    ⟨at_split (by simpa using hline) rfl rfl, not_before_split hline rfl hbefore,
      word_at_split (a := before ++ [47#u8]) (r := 47#u8 :: (user ++ after)) (by simp [hline]) (by simp),
      segment_split (a := before ++ 47#u8 :: dir) (s := 47#u8) (b := c) (r := r ++ after)
        (by simp [hline, hc]) (by simp; omega) (by simp; omega) (Or.inl rfl) hsep⟩
  refine ⟨before.length, before.length + 1 + dir.length + 1, ?_, private_split (a := before ++ (47#u8 :: dir ++ [47#u8])) (by simp [hline])
    (by simp; omega) hne hname hafter hlist⟩
  rcases hdir with rfl | rfl
  · exact Or.inl hhome
  · exact Or.inr (Or.inl hhome)

/-- macOS の `/Users/<user>` は、名前が一覧に無ければ見つかる。前提は、直前のバイトが別のパスの続き（`PathWord`）でないこと、
名前が空でなく名前を終えるバイトを含まないこと、名前の直後が行の終わりか名前を終えるバイトであること。 -/
theorem macos_home_is_found (line : Slice Std.U8) (before user after : List Std.U8)
    (hline : line.val = before ++ (47#u8 :: usersDir ++ 47#u8 :: (user ++ after)))
    (hbefore : ∀ b ∈ before.getLast?, ¬ PathWord b.val) (hne : user ≠ []) (hname : ∀ b ∈ user, ¬ EndsName b.val)
    (hafter : ∀ b ∈ after.head?, EndsName b.val) (hlist : user ∉ allowedNames) :
    exposes_home line ⦃ b => b = true ⦄ :=
  unix_home_is_found usersDir (Or.inl rfl) line before user after hline hbefore hne hname hafter hlist

/-- Linux の `/home/<user>` は、名前が一覧に無ければ見つかる。前提は、直前のバイトが別のパスの続き（`PathWord`）でないこと、
名前が空でなく名前を終えるバイトを含まないこと、名前の直後が行の終わりか名前を終えるバイトであること。 -/
theorem linux_home_is_found (line : Slice Std.U8) (before user after : List Std.U8)
    (hline : line.val = before ++ (47#u8 :: homeDir ++ 47#u8 :: (user ++ after)))
    (hbefore : ∀ b ∈ before.getLast?, ¬ PathWord b.val) (hne : user ≠ []) (hname : ∀ b ∈ user, ¬ EndsName b.val)
    (hafter : ∀ b ∈ after.head?, EndsName b.val) (hlist : user ∉ allowedNames) :
    exposes_home line ⦃ b => b = true ⦄ :=
  unix_home_is_found homeDir (Or.inr rfl) line before user after hline hbefore hne hname hafter hlist

/-- Windows の `<drive>:\Users\<user>` と `<drive>:/Users/<user>` は、名前が一覧に無ければ見つかる。前提は、直前のバイトが英数字（`Alphanumeric`）でないこと、
名前が空でなく名前を終えるバイトを含まないこと、名前の直後が行の終わりか名前を終えるバイトであること。 -/
theorem windows_home_is_found (line : Slice Std.U8) (before dir user after : List Std.U8) (drive s1 s2 : Std.U8)
    (hline : line.val = before ++ (drive :: 58#u8 :: s1 :: dir ++ s2 :: (user ++ after)))
    (hdrive : Letter drive.val) (hs1 : Separator s1.val) (hs2 : Separator s2.val) (hdir : dir ∈ windowsDirs)
    (hbefore : ∀ b ∈ before.getLast?, ¬ Alphanumeric b.val) (hne : user ≠ [])
    (hname : ∀ b ∈ user, ¬ EndsName b.val) (hafter : ∀ b ∈ after.head?, EndsName b.val)
    (hlist : user ∉ allowedNames) : exposes_home line ⦃ b => b = true ⦄ := by
  step as ⟨ b, hb ⟩
  rw [hb]
  obtain ⟨c, r, hc, hsep⟩ := name_cons hne hname
  have hfirst : dir.length = 5 ∧ ∃ d t, dir = d :: t ∧ ¬ Separator d.val := by
    simp only [windowsDirs, usersDir, List.mem_cons, List.not_mem_nil, or_false] at hdir
    rcases hdir with rfl | rfl | rfl <;> exact ⟨rfl, _, _, rfl, by simp [Separator]⟩
  obtain ⟨h5, d, t, hd, hdsep⟩ := hfirst
  refine ⟨before.length, before.length + 9, Or.inr (Or.inr ⟨at_split (by simpa using hline) rfl hdrive,
    not_before_split hline rfl hbefore,
    word_at_split (a := before ++ [drive]) (r := s1 :: dir ++ s2 :: (user ++ after)) (by simp [hline]) (by simp),
    before.length + 3,
    segment_split (a := before ++ [drive, 58#u8]) (s := s1) (b := d) (r := t ++ s2 :: (user ++ after))
      (by simp [hline, hd]) (by simp) (by simp) hs1 hdsep,
    ⟨dir, hdir, word_at_split (a := before ++ [drive, 58#u8, s1]) (r := s2 :: (user ++ after))
      (by simp [hline]) (by simp)⟩,
    segment_split (a := before ++ drive :: 58#u8 :: s1 :: dir) (s := s2) (b := c) (r := r ++ after)
      (by simp [hline, hc]) (by simp [h5]) (by simp [h5]) hs2 hsep⟩),
    private_split (a := before ++ (drive :: 58#u8 :: s1 :: dir ++ [s2])) (by simp [hline]) (by simp [h5])
      hne hname hafter hlist⟩

/-- 名前が `ab` の macOS のホームのパスを、`=` と `/` で挟んだ行。 -/
def macosLine : Slice Std.U8 := Array.to_slice (Array.make 11#usize [
  61#u8, 47#u8, 85#u8, 115#u8, 101#u8, 114#u8, 115#u8, 47#u8, 97#u8, 98#u8, 47#u8])

/-- 名前が `ab` の Linux のホームのパスを、`=` と `/` で挟んだ行。 -/
def linuxLine : Slice Std.U8 := Array.to_slice (Array.make 10#usize [
  61#u8, 47#u8, 104#u8, 111#u8, 109#u8, 101#u8, 47#u8, 97#u8, 98#u8, 47#u8])

/-- 名前が `ab` で、区切りが `\` の Windows のホームのパスを、`=` と `/` で挟んだ行。 -/
def windowsLine : Slice Std.U8 := Array.to_slice (Array.make 13#usize [
  61#u8, 67#u8, 58#u8, 92#u8, 85#u8, 115#u8, 101#u8, 114#u8, 115#u8, 92#u8, 97#u8, 98#u8, 47#u8])

/-- 3種類の OS の定理の前提の充足例。前が `=`、名前が `ab`、後ろが `/` のとき、前後と名前の前提がすべて成り立ち、
3つの定理を `macosLine`、`linuxLine`、`windowsLine` に適用できる。 -/
theorem found_premises_hold :
    let before : List Std.U8 := [61#u8]
    let user : List Std.U8 := [97#u8, 98#u8]
    let after : List Std.U8 := [47#u8]
    (∀ b ∈ before.getLast?, ¬ PathWord b.val) ∧ (∀ b ∈ before.getLast?, ¬ Alphanumeric b.val) ∧
    user ≠ [] ∧ (∀ b ∈ user, ¬ EndsName b.val) ∧ (∀ b ∈ after.head?, EndsName b.val) ∧ user ∉ allowedNames ∧
    exposes_home macosLine ⦃ b => b = true ⦄ ∧ exposes_home linuxLine ⦃ b => b = true ⦄ ∧
    exposes_home windowsLine ⦃ b => b = true ⦄ := by
  intro before user after
  have h1 : ∀ b ∈ before.getLast?, ¬ PathWord b.val := by simp [before, PathWord, Alphanumeric, Letter]
  have h2 : ∀ b ∈ before.getLast?, ¬ Alphanumeric b.val := by simp [before, Alphanumeric, Letter]
  have h3 : user ≠ [] := by simp [user]
  have h4 : ∀ b ∈ user, ¬ EndsName b.val := by simp [user, EndsName, Separator, Bracket, Punctuation]
  have h5 : ∀ b ∈ after.head?, EndsName b.val := by simp [after, EndsName, Separator]
  have h6 : user ∉ allowedNames := by simp [user, allowedNames]
  exact ⟨h1, h2, h3, h4, h5, h6,
    macos_home_is_found macosLine before user after rfl h1 h3 h4 h5 h6,
    linux_home_is_found linuxLine before user after rfl h1 h3 h4 h5 h6,
    windows_home_is_found windowsLine before usersDir user after 67#u8 92#u8 92#u8 rfl (by simp [Letter])
      (Or.inr rfl) (Or.inr rfl) (by simp [windowsDirs]) h2 h3 h4 h5 h6⟩

/-- `/home/runner` だけの行。 -/
def runnerLine : Slice Std.U8 := Array.to_slice (Array.make 12#usize [
  47#u8, 104#u8, 111#u8, 109#u8, 101#u8, 47#u8, 114#u8, 117#u8, 110#u8, 110#u8, 101#u8, 114#u8])

/-- `allowed_names_pass` の前提の充足例。`runnerLine` のどの位置のホームのパスも、名前は許可したものである。
位置 0 にホームのパスがあるので、この前提は空虚に成り立つのではない。 -/
theorem runner_home_is_allowed :
    (∀ i p, HomeAt runnerLine.val i p → AllowedName runnerLine.val p) ∧ HomeAt runnerLine.val 0 6 := by
  have hv : runnerLine.val = 47#u8 :: homeDir ++ 47#u8 :: [114#u8, 117#u8, 110#u8, 110#u8, 101#u8, 114#u8] := rfl
  have hseg : Segment runnerLine.val 5 6 :=
    segment_split (a := 47#u8 :: homeDir) (r := [117#u8, 110#u8, 110#u8, 101#u8, 114#u8]) hv rfl rfl (Or.inl rfl)
      (by simp [Separator])
  have hallowed : AllowedName runnerLine.val 6 :=
    ⟨[114#u8, 117#u8, 110#u8, 110#u8, 101#u8, 114#u8], by simp [allowedNames],
      word_at_split (a := 47#u8 :: homeDir ++ [47#u8]) (r := []) hv rfl, fun h => absurd h (by simp [hv, homeDir])⟩
  have hslash : ∀ i, At runnerLine.val i (· = 47) → ¬ Before runnerLine.val i PathWord → i = 0 := by
    rintro i ⟨h, h47⟩ hb
    have hi : i < 12 := h
    simp only [hv, homeDir] at h47
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by
      omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp at h47 ⊢
    exact hb ⟨by omega, at_split (a := [47#u8, 104#u8, 111#u8, 109#u8]) hv rfl
      (Or.inl (Or.inl (by simp [Letter])))⟩
  refine ⟨?_, Or.inr (Or.inl ⟨at_split (a := []) hv rfl rfl, fun h => absurd h.1 (by simp),
    word_at_split (a := [47#u8]) hv rfl, hseg⟩)⟩
  rintro i p (⟨h, hb, ⟨_, hw⟩, _⟩ | ⟨h, hb, _, hs⟩ | ⟨_, _, ⟨hl, hw⟩, _⟩)
  · obtain rfl := hslash i h hb
    have := hw 0 (by simp [usersDir]) (by simp [hv, homeDir])
    simp [hv, homeDir, usersDir] at this
  · obtain rfl := hslash i h hb
    exact hseg.unique hs ▸ hallowed
  · have hi : i + 1 < 12 := hl
    have := hw 0 (by simp) hi
    simp only [hv, homeDir] at this
    have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this

/-- `allowed_names_pass` を `runnerLine` に適用した結果。`/home/runner` だけの行は通る。 -/
theorem runner_line_passes : exposes_home runnerLine ⦃ b => b = false ⦄ :=
  allowed_names_pass runnerLine runner_home_is_allowed.1

end fraktory_tool_decision.HomePath
