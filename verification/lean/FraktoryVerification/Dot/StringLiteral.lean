import FraktoryVerification.Generated.FraktoryDot
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-dot/src/string_literal.rs` の証明

`read` がどのバイト列でも panic せず、次のとおりに動くことを示す。

- 文字列は、エスケープされていない最初の `"` で終わる。
- 値は、4 つのエスケープ（`\"`、`\n`、`\t`、`\\`）を戻したバイト列になる。
- ほかの `\x` と、閉じない入力は拒む。

文字列の構文の規則なので、対応する Quint のモデルは無い。
-/

namespace fraktory_dot

open string_literal

/-- `\` の後の `e` が表すバイト `p`。Rust の関数を参照せず、ここに直接書く。 -/
inductive Escape : Std.U8 → Std.U8 → Prop
  | quote : Escape 34#u8 34#u8
  | lineFeed : Escape 110#u8 10#u8
  | tab : Escape 116#u8 9#u8
  | backslash : Escape 92#u8 92#u8

/-- `l` の `i` から `j` の手前までは、`"` でも `\` でもないバイトと、4 つのエスケープの並びで、`v` を表す。 -/
inductive StringChars (l : List Std.U8) : Nat → Nat → List Std.U8 → Prop
  | nil (i : Nat) : StringChars l i i []
  | plain {i j : Nat} {b : Std.U8} {v : List Std.U8} (hb : l[i]? = some b) (hq : b ≠ 34#u8) (hs : b ≠ 92#u8)
      (h : StringChars l (i + 1) j v) : StringChars l i j (b :: v)
  | escape {i j : Nat} {e p : Std.U8} {v : List Std.U8} (hb : l[i]? = some 92#u8) (he : l[i + 1]? = some e)
      (hp : Escape e p) (h : StringChars l (i + 2) j v) : StringChars l i j (p :: v)

/-- `j` から先は `StringChars` で読めない: 閉じる `"`、入力の終わり、`\` で終わる入力、ほかの `\x`。 -/
def StringStops (l : List Std.U8) (j : Nat) : Prop :=
  l[j]? = some 34#u8 ∨ l[j]? = none ∨ (l[j]? = some 92#u8 ∧ ∀ e p, l[j + 1]? = some e → ¬ Escape e p)

/-- `start` から読んだ結果の意味。 -/
def IsStringLiteral (l : List Std.U8) (start : Nat) : StringLiteral → Prop
  | .Closed value e => ∃ j, StringChars l start j value.val ∧ l[j]? = some 34#u8 ∧ e.val = j + 1
  | .Unterminated => ∃ j v, StringChars l start j v ∧
      (l[j]? = none ∨ (l[j]? = some 92#u8 ∧ l[j + 1]? = none))
  | .InvalidEscape a => ∃ v x, StringChars l start a.val v ∧
      l[a.val]? = some 92#u8 ∧ l[a.val + 1]? = some x ∧ ∀ p, ¬ Escape x p

theorem StringChars.append {l : List Std.U8} {i j k : Nat} {v w : List Std.U8} (h : StringChars l i j v)
    (h' : StringChars l j k w) : StringChars l i k (v ++ w) := by
  induction h with
  | nil => exact h'
  | plain hb hq hs _ ih => exact .plain hb hq hs (ih h')
  | escape hb he hp _ ih => exact .escape hb he hp (ih h')

/-- 値は、書かれたバイトの数より長くならない。 -/
theorem StringChars.length_le {l : List Std.U8} {i j : Nat} {v : List Std.U8} (h : StringChars l i j v) :
    i + v.length ≤ j := by
  induction h with
  | nil => simp
  | plain _ _ _ _ ih => simp only [List.length_cons]; scalar_tac
  | escape _ _ _ _ ih => simp only [List.length_cons]; scalar_tac

theorem Escape.unique {e p q : Std.U8} (h : Escape e p) (h' : Escape e q) : p = q := by
  cases h <;> cases h' <;> rfl

/-- 読める所まで読んだ範囲と値は 1 通りに決まる。閉じる `"` が「エスケープされていない最初の `"`」であることの根拠。 -/
theorem StringChars.unique {l : List Std.U8} {i j k : Nat} {v w : List Std.U8} (h : StringChars l i j v)
    (hj : StringStops l j) (h' : StringChars l i k w) (hk : StringStops l k) : j = k ∧ v = w := by
  induction h generalizing w with
  | nil i =>
    cases h' with
    | nil => exact ⟨rfl, rfl⟩
    | plain hb hq hs _ =>
      rcases hj with h | h | ⟨h, _⟩
      · exact absurd (Option.some.inj (hb.symm.trans h)) hq
      · exact absurd (hb.symm.trans h) (by simp)
      · exact absurd (Option.some.inj (hb.symm.trans h)) hs
    | escape hb he hp _ =>
      rcases hj with h | h | ⟨_, h⟩
      · rw [hb] at h; simp at h
      · rw [hb] at h; simp at h
      · exact absurd hp (h _ _ he)
  | plain hb hq hs _ ih =>
    cases h' with
    | nil =>
      rcases hk with h | h | ⟨h, _⟩
      · exact absurd (Option.some.inj (hb.symm.trans h)) hq
      · exact absurd (hb.symm.trans h) (by simp)
      · exact absurd (Option.some.inj (hb.symm.trans h)) hs
    | plain hb' _ _ h' =>
      obtain rfl := Option.some.inj (hb.symm.trans hb')
      obtain ⟨rfl, rfl⟩ := ih hj h'
      exact ⟨rfl, rfl⟩
    | escape hb' _ _ _ => exact absurd (Option.some.inj (hb.symm.trans hb')) hs
  | escape hb he hp _ ih =>
    cases h' with
    | nil =>
      rcases hk with h | h | ⟨_, h⟩
      · rw [hb] at h; simp at h
      · rw [hb] at h; simp at h
      · exact absurd hp (h _ _ he)
    | plain hb' _ hs _ => exact absurd (Option.some.inj (hb'.symm.trans hb)) hs
    | escape _ he' hp' h' =>
      obtain rfl := Option.some.inj (he.symm.trans he')
      obtain rfl := hp.unique hp'
      obtain ⟨rfl, rfl⟩ := ih hj h'
      exact ⟨rfl, rfl⟩

/-- 添字の範囲の中では、読んだバイトが `getElem?` の値になる。 -/
theorem getElem?_of_eq {l : List Std.U8} {i : Nat} {b : Std.U8} (h : i < l.length) (hb : b = l[i]) :
    l[i]? = some b := by
  rw [hb, List.getElem?_eq_getElem h]

-- [lean->req~attractor-dot-string-value~1]
/-- `unescape` は panic せず、4 つのエスケープだけをその表すバイトに直す。 -/
@[step]
theorem unescape_spec (e : Std.U8) : unescape e ⦃ r => ∀ p, r = some p ↔ Escape e p ⦄ := by
  unfold unescape
  split <;> simp only [WP.spec_ok] <;> intro p <;> constructor <;> intro h
  all_goals first
    | (cases h; constructor)
    | (cases h; done)
    | (rename_i h1 h2 h3 h4
       cases h
       exacts [(h1 rfl).elim, (h2 rfl).elim, (h3 rfl).elim, (h4 rfl).elim])

/-! 非形式の筋: ループ不変条件は「`start` から `index` の手前までが `value` を表す」。1 周ごとに、普通のバイトなら
1 つ、エスケープなら 2 つ進み、値が 1 つ伸びる。値の長さは進んだ数を超えないので、`push` は失敗しない。 -/
/-- `read` は panic せず、結果は `IsStringLiteral` のとおりになる。 -/
@[step]
theorem read_spec (source : Slice Std.U8) (start : Std.Usize) :
    string_literal.read source start ⦃ r => IsStringLiteral source.val start.val r ⦄ := by
  unfold string_literal.read read_loop
  apply loop.spec_decr_nat (fun (s : alloc.vec.Vec Std.U8 × Std.Usize) => source.length - s.2.val)
    (fun s => StringChars source.val start.val s.2.val s.1.val)
  · rintro ⟨value, i⟩ hinv
    simp only at hinv ⊢
    unfold read_loop.body
    dsimp only
    split
    · rename_i hlt
      have hlt' : i.val < source.val.length := by scalar_tac
      have hlen := hinv.length_le
      step as ⟨ b, hb ⟩
      have hb' := getElem?_of_eq hlt' hb
      split
      · rename_i hq
        subst hq
        step as ⟨ e, he ⟩
        exact ⟨i.val, hinv, hb', he⟩
      · rename_i hq
        split
        · rename_i hs
          subst hs
          step as ⟨ n, hn ⟩
          split
          · rename_i hge
            simp only [WP.spec_ok]
            refine ⟨i.val, value.val, hinv, .inr ⟨hb', ?_⟩⟩
            exact List.getElem?_eq_none (by scalar_tac)
          · rename_i hge
            step as ⟨ x, hx ⟩
            have hx' : source.val[i.val + 1]? = some x := by
              rw [← hn]
              exact getElem?_of_eq (by scalar_tac) hx
            step as ⟨ o, ho ⟩
            split
            · simp only [WP.spec_ok]
              refine ⟨value.val, x, hinv, hb', hx', fun p hp => ?_⟩
              exact absurd ((ho p).mpr hp) (by simp)
            · rename_i p
              step as ⟨ value', hv ⟩
              step as ⟨ i', hi ⟩
              refine ⟨?_, by scalar_tac⟩
              rw [hv, hi]
              exact hinv.append (.escape hb' hx' ((ho p).mp rfl) (.nil _))
        · rename_i hs
          step as ⟨ value', hv ⟩
          step as ⟨ i', hi ⟩
          refine ⟨?_, by scalar_tac⟩
          rw [hv, hi]
          exact hinv.append (.plain hb' hq hs (.nil _))
    · simp only [WP.spec_ok]
      refine ⟨i.val, value.val, hinv, .inl ?_⟩
      exact List.getElem?_eq_none (by scalar_tac)
  · exact .nil _

/-- 閉じた文字列は、閉じていないとは判定されない。 -/
theorem StringChars.not_unterminated {l : List Std.U8} {i j : Nat} {v : List Std.U8} (h : StringChars l i j v)
    (hj : l[j]? = some 34#u8) : ¬ IsStringLiteral l i .Unterminated := by
  rintro ⟨k, w, hk, hend⟩
  have hstop : StringStops l k := by
    rcases hend with hn | ⟨hs, hn⟩
    · exact .inr (.inl hn)
    · exact .inr (.inr ⟨hs, fun e p he => by rw [hn] at he; simp at he⟩)
  obtain ⟨rfl, _⟩ := hk.unique hstop h (.inl hj)
  rcases hend with hn | ⟨hs, _⟩
  · rw [hj] at hn; simp at hn
  · rw [hj] at hs; simp at hs

/-- 閉じた文字列は、エスケープの誤りとは判定されない。 -/
theorem StringChars.not_invalid_escape {l : List Std.U8} {i j : Nat} {v : List Std.U8} (h : StringChars l i j v)
    (hj : l[j]? = some 34#u8) (a : Std.Usize) : ¬ IsStringLiteral l i (.InvalidEscape a) := by
  rintro ⟨w, x, hk, hs, hx, hp⟩
  have hstop : StringStops l a.val :=
    .inr (.inr ⟨hs, fun e p he => by rw [hx] at he; cases he; exact hp p⟩)
  obtain ⟨hja, _⟩ := hk.unique hstop h (.inl hj)
  rw [hja, hj] at hs
  simp at hs

-- [lean->req~attractor-dot-string-value~1]
/-- 閉じた文字列は必ず読める。`start` から `j` の手前までが `v` を表し、`j` に `"` があれば、値は `v`、終わりは `j + 1`。 -/
theorem read_closed (source : Slice Std.U8) (start : Std.Usize) (j : Nat) (v : List Std.U8)
    (h : StringChars source.val start.val j v) (hj : source.val[j]? = some 34#u8) :
    string_literal.read source start ⦃ r => ∃ value e, r = .Closed value e ∧ value.val = v ∧ e.val = j + 1 ⦄ := by
  apply WP.spec_mono (read_spec source start)
  intro r hr
  cases r with
  | Closed value e =>
    obtain ⟨k, hk, hq, he⟩ := hr
    obtain ⟨rfl, hv⟩ := hk.unique (.inl hq) h (.inl hj)
    exact ⟨value, e, rfl, hv, he⟩
  | Unterminated => exact absurd hr (h.not_unterminated hj)
  | InvalidEscape a => exact absurd hr (h.not_invalid_escape hj a)

end fraktory_dot
