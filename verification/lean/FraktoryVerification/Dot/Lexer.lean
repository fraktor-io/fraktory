import FraktoryVerification.Dot.Blank
open Aeneas Aeneas.Std Result

/-!
# `crates/fraktory-dot/src/lexer.rs` の字句の証明

`next_token` がどのバイト列でも panic せず、空白とコメントを飛ばした位置が `"` のときだけ文字列を読むことを示す。
文字列の範囲の中では空白とコメントを飛ばさないので、文字列の中の `//` と `/*` は値に残る。

`string_literal::read` だけの性質では、`"` より先にコメントとして読む誤りを見つけられない。この振り分けを示すのが
`next_token_spec` と `next_token_reads_string` である。

予約語の一覧と行番号の値は、例のテストと PBT で確かめる。ここでは panic しないことだけを示す。
-/

namespace fraktory_dot

open lexer token

/-- 予約語との比較は panic しない。 -/
@[step]
private theorem equal_total (left right : Slice Std.U8) : bytes.equal left right ⦃ _ => True ⦄ := by
  unfold bytes.equal
  dsimp only
  split
  · simp
  · rename_i heq
    simp only [bne_iff_ne, ne_eq, not_not] at heq
    have hlen : left.length = right.length := by simpa using congrArg UScalar.val heq
    unfold bytes.equal_loop
    apply loop.spec_decr_nat (fun (i : Std.Usize) => left.length - i.val) (fun _ => True)
    · intro i _
      unfold bytes.equal_loop.body
      dsimp only
      split
      · step
        step
        split
        · simp
        · step
          scalar_tac
      · simp
    · trivial

@[step]
private theorem keyword_total (w : Slice Std.U8) : keyword w ⦃ _ => True ⦄ := by
  unfold keyword
  step*

@[step]
private theorem is_word_total (b : Std.U8) : is_word b ⦃ _ => True ⦄ := by
  unfold is_word
  split_ifs <;> (try split) <;> simp

/-- 語の終わりは、始まりより前にも、入力の終わりより後にもならない。 -/
@[step]
private theorem word_end_spec (source : Slice Std.U8) (start : Std.Usize) (hs : start.val ≤ source.length) :
    word_end source start ⦃ e => start.val ≤ e.val ∧ e.val ≤ source.length ⦄ := by
  unfold word_end word_end_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => source.length - i.val)
    (fun (i : Std.Usize) => start.val ≤ i.val ∧ i.val ≤ source.length)
  · rintro i ⟨h1, h2⟩
    unfold word_end_loop.body
    dsimp only
    split
    · step as ⟨ b, hb ⟩
      step as ⟨ c ⟩
      split
      · step as ⟨ n, hn ⟩
        refine ⟨?_, ?_, ?_⟩ <;> scalar_tac
      · simp only [WP.spec_ok]
        exact ⟨h1, h2⟩
    · simp only [WP.spec_ok]
      exact ⟨h1, h2⟩
  · exact ⟨le_refl _, hs⟩

@[step]
private theorem line_breaks_total (source : Slice Std.U8) (start e : Std.Usize) :
    line_breaks source start e ⦃ _ => True ⦄ := by
  unfold line_breaks line_breaks_loop
  apply loop.spec_decr_nat (fun (s : Std.Usize × Std.Usize) => source.length - s.2.val) (fun _ => True)
  · rintro ⟨count, i⟩ _
    unfold line_breaks_loop.body
    dsimp only
    split
    · split
      · step as ⟨ b, hb ⟩
        split <;> step*
      · simp
    · simp
  · trivial

@[step]
private theorem advance_spec (source : Slice Std.U8) (p : Position) (offset : Std.Usize) :
    advance source p offset ⦃ q => q.offset = offset ⦄ := by
  unfold advance
  step
  simp [lift]

@[step]
private theorem on_one_line_spec (kind : TokenKind) (start : Position) (e : Std.Usize) :
    on_one_line kind start e ⦃ t => t.kind = kind ⦄ := by
  unfold on_one_line
  simp

@[step]
private theorem error_spec (line : Std.Usize) (reason : read_error_reason.ReadErrorReason) :
    read_error.ReadError.new line reason ⦃ e => e.reason = reason ⦄ := by
  unfold read_error.ReadError.new
  simp

/-- `s` の `"` から始まる文字列を読んだ字句か誤りの意味。 -/
def IsText (l : List Std.U8) (s : Nat) : core.result.Result Token read_error.ReadError → Prop
  | .Ok t => ∃ value, t.kind = .Text value ∧ IsStringLiteral l (s + 1) (.Closed value t.end.offset)
  | .Err e => (e.reason = .UnterminatedString ∧ IsStringLiteral l (s + 1) .Unterminated) ∨
      (e.reason = .InvalidEscape ∧ ∃ a, IsStringLiteral l (s + 1) (.InvalidEscape a))

/-- 文字列に関わらない結果: 文字列の字句でも、文字列とコメントの誤りでもない。 -/
def IsOther : core.result.Result Token read_error.ReadError → Prop
  | .Ok t => ∀ value, t.kind ≠ .Text value
  | .Err e => e.reason = .UnexpectedCharacter

@[step]
private theorem text_spec (source : Slice Std.U8) (start : Position) (h : start.offset.val < source.length) :
    text source start ⦃ r => IsText source.val start.offset.val r ⦄ := by
  unfold text
  step as ⟨ n, hn ⟩
  step as ⟨ r, hr ⟩
  rw [hn] at hr
  split
  · step as ⟨ p, hp ⟩
    refine ⟨_, rfl, ?_⟩
    simpa only [hp] using hr
  · step as ⟨ e, he ⟩
    exact .inl ⟨he, hr⟩
  · step as ⟨ p, hp ⟩
    step as ⟨ e, he ⟩
    exact .inr ⟨he, _, hr⟩

@[step]
private theorem line_operator_spec (source : Slice Std.U8) (start : Position)
    (h : start.offset.val < source.length) : line_operator source start ⦃ r => IsOther r ⦄ := by
  unfold line_operator
  step as ⟨ n, hn ⟩
  split
  · step as ⟨ b, hb ⟩
    split
    · step as ⟨ m, hm ⟩
      step as ⟨ t, ht ⟩
      simp [IsOther, ht]
    · step as ⟨ m, hm ⟩
      step as ⟨ t, ht ⟩
      simp [IsOther, ht]
    · step as ⟨ e, he ⟩
      exact he
  · step as ⟨ e, he ⟩
    exact he

@[step]
private theorem word_spec (source : Slice Std.U8) (start : Position) (h : start.offset.val < source.length) :
    word source start ⦃ t => ∀ value, t.kind ≠ .Text value ⦄ := by
  unfold word
  step as ⟨ e, h1, h2 ⟩
  step as ⟨ w ⟩
  step as ⟨ o ⟩
  split <;> simp only [bind_ok] <;> step as ⟨ t, ht ⟩ <;> simp [ht]

@[step]
private theorem punctuation_spec (b : Std.U8) :
    punctuation b ⦃ r => ∀ kind, r = some kind → ∀ value, kind ≠ .Text value ⦄ := by
  unfold punctuation
  split <;> simp

/-- 字句を 1 つ読んだ結果の意味。空白とコメントを飛ばし終えた位置 `s` が `"` なら文字列で、ほかなら文字列ではない。
閉じていないコメントの誤りは、コメントが閉じていないときだけ返る。 -/
def IsNextToken (l : List Std.U8) (start : Nat) (r : core.result.Result Token read_error.ReadError) : Prop :=
  (∃ s, Blanks l start s ∧ BlanksStop l s ∧
    ((l[s]? = some 34#u8 ∧ IsText l s r) ∨ (l[s]? ≠ some 34#u8 ∧ IsOther r))) ∨
  (∃ s e, Blanks l start s ∧ UnterminatedBlock l s ∧ r = .Err e ∧ e.reason = .UnterminatedComment)

/-! 非形式の筋: `skip_blank` の結果で分ける。終わった位置のバイトで分けると、`"` の枝だけが `text` を呼び、
ほかの枝はどれも文字列の字句を作らない。 -/
/-- `next_token` は panic せず、結果は `IsNextToken` のとおりになる。 -/
@[step]
theorem next_token_spec (source : Slice Std.U8) (start : Position) :
    next_token source start ⦃ r => IsNextToken source.val start.offset.val r ⦄ := by
  unfold next_token
  step as ⟨ b, hb ⟩
  split
  · obtain ⟨hskip, hstop⟩ := hb
    step as ⟨ p, hp ⟩
    rw [← hp] at hskip hstop
    split
    · have hnone : source.val[p.offset.val]? = none := List.getElem?_eq_none (by scalar_tac)
      step as ⟨ t, ht ⟩
      exact .inl ⟨_, hskip, hstop, .inr ⟨by simp [hnone], by simp [IsOther, ht]⟩⟩
    · have hlt : p.offset.val < source.length := by scalar_tac
      step as ⟨ c, hc ⟩
      have hc' := getElem?_of_eq hlt hc
      split
      · rename_i hq
        subst hq
        step as ⟨ r, hr ⟩
        exact .inl ⟨_, hskip, hstop, .inl ⟨hc', hr⟩⟩
      · rename_i hq
        have hne : source.val[p.offset.val]? ≠ some 34#u8 := by simpa [hc'] using hq
        have other : ∀ r, IsOther r → IsNextToken source.val start.offset.val r :=
          fun r hr => .inl ⟨_, hskip, hstop, .inr ⟨hne, hr⟩⟩
        split
        · step as ⟨ r, hr ⟩
          exact other _ hr
        · step as ⟨ w ⟩
          split
          · step as ⟨ t, ht ⟩
            exact other _ ht
          · step as ⟨ o, ho ⟩
            split
            · step as ⟨ e, he ⟩
              exact other _ he
            · rename_i kind
              step as ⟨ n, hn ⟩
              step as ⟨ t, ht ⟩
              refine other _ fun value => ?_
              rw [ht]
              exact ho kind rfl value
  · obtain ⟨hskip, hopen⟩ := hb
    step as ⟨ p, hp ⟩
    step as ⟨ e, he ⟩
    exact .inr ⟨_, e, hskip, hopen, rfl, he⟩

-- [lean->req~attractor-dot-comments~1]
/-- 空白とコメントの後に、`v` を表す閉じた文字列があれば、必ずその値と終わりを持つ文字列の字句になる。文字列の中に
`//`、`/*`、`*/` があっても変わらない。 -/
theorem next_token_reads_string (source : Slice Std.U8) (start : Position) (s j : Nat) (v : List Std.U8)
    (hskip : Blanks source.val start.offset.val s) (hopen : source.val[s]? = some 34#u8)
    (hv : StringChars source.val (s + 1) j v) (hclose : source.val[j]? = some 34#u8) :
    next_token source start ⦃ r =>
      ∃ t value, r = .Ok t ∧ t.kind = .Text value ∧ value.val = v ∧ t.end.offset.val = j + 1 ⦄ := by
  have hstop : BlanksStop source.val s := by
    refine ⟨fun b hb => ?_, fun h => ?_⟩
    · obtain rfl := Option.some.inj (hopen.symm.trans hb)
      simp [IsSpace]
    · exact absurd (hopen.symm.trans h.1) (by simp)
  apply WP.spec_mono (next_token_spec source start)
  rintro r (⟨s', hskip', hstop', hr⟩ | ⟨s', e, hskip', hblock, _⟩)
  · obtain rfl := hskip.unique hstop.stuck hskip' hstop'.stuck
    rcases hr with ⟨_, hr⟩ | ⟨hne, _⟩
    · cases r with
      | Ok t =>
        obtain ⟨value, hkind, k, hk, hq, he⟩ := hr
        obtain ⟨rfl, hval⟩ := hk.unique (.inl hq) hv (.inl hclose)
        exact ⟨t, value, rfl, hkind, hval, he⟩
      | Err e =>
        rcases hr with ⟨_, hr⟩ | ⟨_, a, hr⟩
        · exact absurd hr (hv.not_unterminated hclose)
        · exact absurd hr (hv.not_invalid_escape hclose a)
    · exact absurd hopen hne
  · obtain rfl := hskip.unique hstop.stuck hskip' hblock.stuck
    exact absurd (hopen.symm.trans hblock.1.1) (by simp)

end fraktory_dot
