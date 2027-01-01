import FraktoryVerification.Generated.FraktoryToolDecision

/-!
# `crates/fraktory-tool-decision/src/workflow/main_failure_issue` の証明

`models/tooling/main_failure_issue.qnt` の不変条件に対応する性質を、任意の長さの Issue の一覧、Issue に記録した失敗の一覧、workflow の一覧について示す。

| Quint の不変条件 | 定理 |
| --- | --- |
| `createsOnlyWithoutOpenIssue` | `createsOnlyWithoutOpenIssue` |
| `commentsOnOpenIssue` | `commentsOnOpenIssue` |
| `touchesOnlyOpenAutomatedIssue` | `touchesOnlyOpenAutomatedIssue` |
| `closesOnlyRecovered` | `closesOnlyRecovered` |
| `recoveryCloses` | `recoveryCloses` |
| `sameAttemptFailureBlocksRecovery` | `sameAttemptFailureBlocksRecovery` |
| `aggregatedRecoversIffAllRecover` | `aggregatedRecoversIffAllRecover` |
| `ignoredRunsDoNothing` | `ignoredRunsDoNothing` |
| `registryAcceptsOnlyClassified` | `registryAcceptsOnlyClassified` |
| `registryNamesTheFault` | `registryNamesTheFault` |

前提のある定理と、含意で述べた定理には、前提を満たす入力と結果を `_satisfiable` の定理で示す。
-/

namespace fraktory_tool_decision.MainFailureIssue

open Aeneas Aeneas.Std WP Result
open workflow.main_failure_issue
open commit_order completion_order failure_comparison issue_action job_conclusion
open job_run registry_fault run_trigger tracked_issue workflow_listing

/-! ### 仕様 -/

/-- 同じジョブの自動の Issue。 -/
def Tracks (i : TrackedIssue) : Prop := i.automated = true ∧ i.same_job = true

/-- main の push か定期実行。 -/
def OnMain (run : JobRun) : Prop := run.trigger = .MainPush ∨ run.trigger = .Schedule

/-- main での失敗か時間切れ。 -/
def Failed (run : JobRun) : Prop := OnMain run ∧ (run.conclusion = .Failure ∨ run.conclusion = .TimedOut)

/-- main での成功。 -/
def Succeeded (run : JobRun) : Prop := OnMain run ∧ run.conclusion = .Success

/-- main での成功で、同じ試行の同じ名前のジョブに失敗も時間切れもない。 -/
def Recovering (run : JobRun) : Prop := Succeeded run ∧ run.same_attempt_failed = false

/-- この実行を記録した自動の Issue がある。閉じた Issue も数える。 -/
def Recorded (issues : List TrackedIssue) : Prop := ∃ i ∈ issues, Tracks i ∧ i.records_run = true

/-- 開いた自動の Issue がある。 -/
def HasOpen (issues : List TrackedIssue) : Prop := ∃ i ∈ issues, Tracks i ∧ i.open = true

/-- 新しいコミットの成功か、同じコミットの、失敗より後に終わった成功。 -/
def Recovers (c : FailureComparison) : Prop :=
  c.commit_order = .Newer ∨ (c.commit_order = .Same ∧ c.completion_order = .Later)

/-- 記録した失敗が1件以上あり、そのどれもがなくなった。 -/
def AllRecovered (cs : List FailureComparison) : Prop := cs ≠ [] ∧ ∀ c ∈ cs, Recovers c

/-- 成功で閉じてよい Issue。 -/
def Closable (i : TrackedIssue) : Prop := Tracks i ∧ i.open = true ∧ AllRecovered i.failures.val

/-- `decide` の結果を、入力だけから決める仕様。 -/
def Decided (run : JobRun) (issues : List TrackedIssue) : IssueAction → Prop
  | .NoOp => (Failed run → Recorded issues) ∧ (Recovering run → ∀ i ∈ issues, ¬Closable i)
  | .CreateIssue => Failed run ∧ ¬Recorded issues ∧ ¬HasOpen issues
  | .CommentExisting n =>
      Failed run ∧ ¬Recorded issues ∧ ∃ i ∈ issues, Tracks i ∧ i.open = true ∧ i.number = n
  | .CloseIssue n => Recovering run ∧ ∃ i ∈ issues, Closable i ∧ i.number = n

/-! ### 走査 -/

@[step]
theorem tracks_job_spec (i : TrackedIssue) : i.tracks_job ⦃ b => b = true ↔ Tracks i ⦄ := by
  unfold TrackedIssue.tracks_job Tracks
  split <;> simp_all

@[local step]
private theorem recovers_spec (c : FailureComparison) : c.recovers ⦃ b => b = true ↔ Recovers c ⦄ := by
  obtain ⟨commit, completion⟩ := c
  cases commit <;> cases completion <;> simp [FailureComparison.recovers, Recovers]

/-- 先頭の `n + 1` 件は、先頭の `n` 件と `n` 番目。 -/
theorem mem_take_succ {α : Type} {l : List α} {n : Nat} (h : n < l.length) (x : α) :
    x ∈ l.take (n + 1) ↔ x ∈ l.take n ∨ x = l[n] := by
  rw [List.take_succ_eq_append_getElem h, List.mem_append, List.mem_singleton]

/-- 記録した失敗が1件以上あり、そのどれもがなくなったときに限り、全部なくなったと扱う。

証明の筋: 見終えた失敗はどれもなくなっている、を走査の不変条件にする。なくなっていない失敗を見つけたら、それが反例になる。
最後まで見たら、残る条件は一覧が空でないことだけになる。

Quint: models/tooling/main_failure_issue.qnt :: aggregatedRecoversIffAllRecover -/
@[step]
theorem aggregatedRecoversIffAllRecover (failures : Slice FailureComparison) :
    recovery.all_failures_recovered failures ⦃ b => b = true ↔ AllRecovered failures.val ⦄ := by
  unfold recovery.all_failures_recovered recovery.all_failures_recovered_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => failures.length - i.val)
    (fun i => i.val ≤ failures.length ∧ ∀ c ∈ failures.val.take i.val, Recovers c)
  · rintro index ⟨hi, seen⟩
    unfold recovery.all_failures_recovered_loop.body
    dsimp only
    split
    · have hlt : index.val < failures.val.length := by scalar_tac
      step as ⟨failure, hfailure⟩
      have mem : failure ∈ failures.val := hfailure ▸ List.getElem_mem hlt
      step as ⟨b, hb⟩
      split
      · rename_i gone
        step as ⟨next, hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hnext]
        intro c hc
        rcases (mem_take_succ hlt c).mp hc with old | rfl
        · exact seen c old
        · rw [← hfailure]
          exact hb.mp gone
      · rename_i remains
        simp only [WP.spec_ok]
        exact iff_of_false (by simp) fun all => remains (hb.mpr (all.2 failure mem))
    · have all : failures.val.take index.val = failures.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      step as ⟨empty, hempty⟩
      simpa [hempty, AllRecovered] using fun (_ : ¬failures.val = []) => seen
  · exact ⟨Nat.zero_le _, by simp⟩

/-- `Vec` をスライスとして読んでも、中身は変わらない。 -/
private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref, alloc.vec.Vec.val]

/-- 記録のない失敗の途中の結果。見終えた Issue に開いたものがあれば追記、なければ作成。 -/
def Reported (seen : List TrackedIssue) (a : IssueAction) : Prop :=
  ¬Recorded seen ∧
    ((a = .CreateIssue ∧ ¬HasOpen seen) ∨
      ∃ i ∈ seen, Tracks i ∧ i.open = true ∧ a = .CommentExisting i.number)

theorem report_failure_spec (issues : Slice TrackedIssue) :
    decide.report_failure issues ⦃ a =>
      (a = .NoOp ∧ Recorded issues.val) ∨ Reported issues.val a ⦄ := by
  unfold decide.report_failure decide.report_failure_loop
  apply loop.spec_decr_nat (fun (p : IssueAction × Std.Usize) => issues.length - p.2.val)
    (fun p => p.2.val ≤ issues.length ∧ Reported (issues.val.take p.2.val) p.1)
  · rintro ⟨action, index⟩ ⟨hi, seen, result⟩
    dsimp only at hi seen result
    unfold decide.report_failure_loop.body
    dsimp only
    split
    · have hlt : index.val < issues.val.length := by scalar_tac
      step as ⟨issue, hissue⟩
      have mem : issue ∈ issues.val := hissue ▸ List.getElem_mem hlt
      have cut (x : TrackedIssue) := mem_take_succ hlt x
      rw [← hissue] at cut
      step as ⟨b, hb⟩
      split
      · rename_i tracked
        split
        · rename_i records
          simp only [WP.spec_ok]
          exact Or.inl ⟨trivial, issue, mem, hb.mp tracked, records⟩
        · rename_i fresh
          have notRecorded : ¬Recorded (issues.val.take (index.val + 1)) := by
            rintro ⟨x, hx, tx, rx⟩
            rcases (cut x).mp hx with old | rfl
            · exact seen ⟨x, old, tx, rx⟩
            · exact fresh rx
          split
          · rename_i isOpen
            step as ⟨next, hnext⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hnext]
            exact ⟨notRecorded, Or.inr ⟨issue, (cut issue).mpr (Or.inr rfl), hb.mp tracked, isOpen, rfl⟩⟩
          · rename_i closed
            step as ⟨next, hnext⟩
            refine ⟨by scalar_tac, ?_, by scalar_tac⟩
            rw [hnext]
            refine ⟨notRecorded, ?_⟩
            rcases result with ⟨ha, hnone⟩ | ⟨x, hx, rest⟩
            · refine Or.inl ⟨ha, ?_⟩
              rintro ⟨x, hx, tx, ox⟩
              rcases (cut x).mp hx with old | rfl
              · exact hnone ⟨x, old, tx, ox⟩
              · exact closed ox
            · exact Or.inr ⟨x, (cut x).mpr (Or.inl hx), rest⟩
      · rename_i foreign
        have other : ¬Tracks issue := fun h => foreign (hb.mpr h)
        step as ⟨next, hnext⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [hnext]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, tx, rx⟩
          rcases (cut x).mp hx with old | rfl
          · exact seen ⟨x, old, tx, rx⟩
          · exact other tx
        · rcases result with ⟨ha, hnone⟩ | ⟨x, hx, rest⟩
          · refine Or.inl ⟨ha, ?_⟩
            rintro ⟨x, hx, tx, ox⟩
            rcases (cut x).mp hx with old | rfl
            · exact hnone ⟨x, old, tx, ox⟩
            · exact other tx
          · exact Or.inr ⟨x, (cut x).mpr (Or.inl hx), rest⟩
    · have all : issues.val.take index.val = issues.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen result
      simp only [WP.spec_ok]
      exact Or.inr ⟨seen, result⟩
  · exact ⟨Nat.zero_le _, by simp [Reported, Recorded, HasOpen]⟩

theorem close_recovered_spec (issues : Slice TrackedIssue) :
    decide.close_recovered issues ⦃ a =>
      (a = .NoOp ∧ ∀ i ∈ issues.val, ¬Closable i) ∨
        ∃ i ∈ issues.val, Closable i ∧ a = .CloseIssue i.number ⦄ := by
  unfold decide.close_recovered decide.close_recovered_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => issues.length - i.val)
    (fun i => i.val ≤ issues.length ∧ ∀ x ∈ issues.val.take i.val, ¬Closable x)
  · rintro index ⟨hi, seen⟩
    unfold decide.close_recovered_loop.body
    dsimp only
    split
    · have hlt : index.val < issues.val.length := by scalar_tac
      step as ⟨issue, hissue⟩
      have mem : issue ∈ issues.val := hissue ▸ List.getElem_mem hlt
      have skip (h : ¬Closable issue) : ∀ x ∈ issues.val.take (index.val + 1), ¬Closable x := by
        intro x hx
        rcases (mem_take_succ hlt x).mp hx with old | rfl
        · exact seen x old
        · rwa [← hissue]
      step as ⟨b, hb⟩
      split
      · rename_i tracked
        split
        · rename_i isOpen
          step as ⟨r, hr⟩
          rw [deref_val] at hr
          split
          · rename_i recovered
            simp only [WP.spec_ok]
            exact Or.inr ⟨issue, mem, ⟨hb.mp tracked, isOpen, hr.mp recovered⟩, rfl⟩
          · rename_i stale
            step as ⟨next, hnext⟩
            exact ⟨by scalar_tac, by rw [hnext]; exact skip fun h => stale (hr.mpr h.2.2), by scalar_tac⟩
        · rename_i closed
          step as ⟨next, hnext⟩
          exact ⟨by scalar_tac, by rw [hnext]; exact skip fun h => closed h.2.1, by scalar_tac⟩
      · rename_i foreign
        step as ⟨next, hnext⟩
        exact ⟨by scalar_tac, by rw [hnext]; exact skip fun h => foreign (hb.mpr h.1), by scalar_tac⟩
    · have all : issues.val.take index.val = issues.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok]
      exact Or.inl ⟨trivial, seen⟩
  · exact ⟨Nat.zero_le _, by simp⟩

/-! ### Issue の判断 -/

/-- `decide` は panic せず、結果は仕様 `Decided` を満たす。 -/
theorem decide_spec (run : JobRun) (issues : Slice TrackedIssue) :
    decide.decide run issues ⦃ a => Decided run issues.val a ⦄ := by
  obtain ⟨trigger, conclusion, blocked⟩ := run
  have report (h : Failed ⟨trigger, conclusion, blocked⟩) (h' : ¬Recovering ⟨trigger, conclusion, blocked⟩) :
      decide.report_failure issues ⦃ a => Decided ⟨trigger, conclusion, blocked⟩ issues.val a ⦄ := by
    apply WP.spec_mono (report_failure_spec issues)
    rintro a (⟨rfl, r⟩ | ⟨r, ⟨rfl, o⟩ | ⟨i, hi, ti, oi, rfl⟩⟩)
    · exact ⟨fun _ => r, fun s => absurd s h'⟩
    · exact ⟨h, r, o⟩
    · exact ⟨h, r, i, hi, ti, oi, rfl⟩
  have close (h : Recovering ⟨trigger, conclusion, blocked⟩) (h' : ¬Failed ⟨trigger, conclusion, blocked⟩) :
      decide.close_recovered issues ⦃ a => Decided ⟨trigger, conclusion, blocked⟩ issues.val a ⦄ := by
    apply WP.spec_mono (close_recovered_spec issues)
    rintro a (⟨rfl, r⟩ | ⟨i, hi, ci, rfl⟩)
    · exact ⟨fun f => absurd f h', fun _ => r⟩
    · exact ⟨h, i, hi, ci, rfl⟩
  unfold decide.decide
  cases trigger <;> cases conclusion <;> cases blocked <;> dsimp only <;>
    first
    | exact report (by simp [Failed, OnMain]) (by simp [Recovering, Succeeded, OnMain])
    | exact close (by simp [Recovering, Succeeded, OnMain]) (by simp [Failed, OnMain])
    | simp [WP.spec_ok, Decided, Failed, Recovering, Succeeded, OnMain]

/-- 記録のない失敗で、開いた自動の Issue がないときに限り、新しい Issue を作る。

Quint: models/tooling/main_failure_issue.qnt :: createsOnlyWithoutOpenIssue -/
theorem createsOnlyWithoutOpenIssue (run : JobRun) (issues : Slice TrackedIssue) :
    decide.decide run issues ⦃ a =>
      a = .CreateIssue ↔ Failed run ∧ ¬Recorded issues.val ∧ ¬HasOpen issues.val ⦄ := by
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | n | n) h
  · simpa using fun f r => absurd (h.1 f) r
  · exact iff_of_true rfl h
  · obtain ⟨_, _, i, hi, ti, oi, _⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun c => c.2.2 ⟨i, hi, ti, oi⟩
  · simp only [reduceCtorEq, false_iff]
    rintro ⟨⟨_, f⟩, _⟩
    rcases f with f | f <;> simp [h.1.1.2] at f

/-- 記録のない失敗で、開いた自動の Issue があるときに限り、追記する。

Quint: models/tooling/main_failure_issue.qnt :: commentsOnOpenIssue -/
theorem commentsOnOpenIssue (run : JobRun) (issues : Slice TrackedIssue) :
    decide.decide run issues ⦃ a =>
      (∃ n, a = .CommentExisting n) ↔ Failed run ∧ ¬Recorded issues.val ∧ HasOpen issues.val ⦄ := by
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | n | n) h
  · simpa using fun f r => absurd (h.1 f) r
  · simpa using fun _ _ => h.2.2
  · obtain ⟨f, r, i, hi, ti, oi, _⟩ := h
    simpa using ⟨f, r, i, hi, ti, oi⟩
  · simp only [reduceCtorEq, exists_const, false_iff]
    rintro ⟨⟨_, f⟩, _⟩
    rcases f with f | f <;> simp [h.1.1.2] at f

/-- 追記か終了の相手は、同じジョブの、開いた、自動の Issue だけ。人が作った Issue には触れない。

Quint: models/tooling/main_failure_issue.qnt :: touchesOnlyOpenAutomatedIssue -/
theorem touchesOnlyOpenAutomatedIssue (run : JobRun) (issues : Slice TrackedIssue) :
    decide.decide run issues ⦃ a => ∀ n, a = .CommentExisting n ∨ a = .CloseIssue n →
      ∃ i ∈ issues.val, Tracks i ∧ i.open = true ∧ i.number = n ⦄ := by
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | m | m) h n
  · simp
  · simp
  · simpa using fun e => e ▸ h.2.2
  · obtain ⟨_, i, hi, ci, ni⟩ := h
    simpa using fun e => e ▸ ⟨i, hi, ci.1, ci.2.1, ni⟩

/-- 閉じるのは、main の成功で、同じ試行の同じ名前のジョブに失敗がなく、その Issue に記録したすべての失敗がなくなったときだけ。

Quint: models/tooling/main_failure_issue.qnt :: closesOnlyRecovered -/
theorem closesOnlyRecovered (run : JobRun) (issues : Slice TrackedIssue) :
    decide.decide run issues ⦃ a => ∀ n, a = .CloseIssue n →
      Recovering run ∧ ∃ i ∈ issues.val, i.number = n ∧ AllRecovered i.failures.val ⦄ := by
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | m | m) h n
  · simp
  · simp
  · simp
  · obtain ⟨s, i, hi, ci, ni⟩ := h
    simpa using fun e => e ▸ ⟨s, i, hi, ni, ci.2.2⟩

/-- 閉じてよい Issue があれば、同じ試行に同じ名前の失敗のない main の成功で必ず閉じる。

Quint: models/tooling/main_failure_issue.qnt :: recoveryCloses -/
theorem recoveryCloses (run : JobRun) (issues : Slice TrackedIssue) (success : Recovering run)
    (closable : ∃ i ∈ issues.val, Closable i) :
    decide.decide run issues ⦃ a => ∃ n, a = .CloseIssue n ⦄ := by
  have notFailed : ¬Failed run := by
    rintro ⟨_, f⟩
    rcases f with f | f <;> simp [success.1.2] at f
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | n | n) h
  · obtain ⟨i, hi, ci⟩ := closable
    exact absurd ci (h.2 success i hi)
  · exact absurd h.1 notFailed
  · exact absurd h.1 notFailed
  · exact ⟨n, rfl⟩

/-- 同じ試行の同じ名前のジョブに失敗か時間切れがあれば、成功では何もしない。閉じてよい Issue があっても閉じない。

Quint: models/tooling/main_failure_issue.qnt :: sameAttemptFailureBlocksRecovery -/
theorem sameAttemptFailureBlocksRecovery (run : JobRun) (issues : Slice TrackedIssue)
    (success : run.conclusion = .Success) (failed : run.same_attempt_failed = true) :
    decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  obtain ⟨trigger, conclusion, sameAttemptFailed⟩ := run
  unfold decide.decide
  cases trigger <;> simp_all [WP.spec_ok]

/-- 飛ばされたジョブ、取り消されたジョブ、main の push と定期実行のほかでは、何もしない。

Quint: models/tooling/main_failure_issue.qnt :: ignoredRunsDoNothing -/
theorem ignoredRunsDoNothing (run : JobRun) (issues : Slice TrackedIssue)
    (ignored : run.trigger = .Other ∨ run.conclusion = .Skipped ∨ run.conclusion = .Cancelled) :
    decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  obtain ⟨trigger, conclusion, _⟩ := run
  unfold decide.decide
  cases trigger <;> cases conclusion <;> simp_all [WP.spec_ok]

/-- 同じ実行の失敗がもう一度届いても、何もしない。 -/
theorem repeatedNotificationDoesNothing (run : JobRun) (issues : Slice TrackedIssue) (failed : Failed run)
    (recorded : Recorded issues.val) :
    decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  apply WP.spec_mono (decide_spec run issues)
  rintro (_ | _ | n | n) h
  · rfl
  · exact absurd recorded h.2.1
  · exact absurd recorded h.2.1
  · obtain ⟨_, f⟩ := failed
    rcases f with f | f <;> simp [h.1.1.2] at f

/-! ### workflow の一覧 -/

/-- 見る一覧に1回だけあるか、理由つきで見ない一覧に1回だけある。 -/
def Classified (l : WorkflowListing) : Prop :=
  (l.monitored.val = 1 ∧ l.ignored.val = 0) ∨
    (l.monitored.val = 0 ∧ l.ignored.val = 1 ∧ l.has_reason = true)

/-- 不備の種類が、一覧での現れ方と合う。 -/
def Names (l : WorkflowListing) (index : Std.Usize) : RegistryFault → Prop
  | .Unclassified i => i = index ∧ l.monitored.val + l.ignored.val = 0
  | .Duplicated i => i = index ∧ 1 < l.monitored.val + l.ignored.val
  | .MissingReason i => i = index ∧ l.monitored.val = 0 ∧ l.ignored.val = 1 ∧ l.has_reason = false

/-- 受け入れたら全件が分類済み。拒否したら、指したファイルより前は分類済みで、そのファイルに名指した不備がある。 -/
def Judged (listings : List WorkflowListing) : core.result.Result Unit RegistryFault → Prop
  | .Ok _ => ∀ l ∈ listings, Classified l
  | .Err fault => ∃ (index : Std.Usize) (h : index.val < listings.length),
      Names listings[index.val] index fault ∧ ∀ l ∈ listings.take index.val, Classified l

theorem Names.not_classified {l : WorkflowListing} {index : Std.Usize} {fault : RegistryFault}
    (h : Names l index fault) : ¬Classified l := by
  cases fault <;> simp only [Names] at h <;> rintro (c | c) <;> first | omega | simp_all

theorem validate_spec (listings : Slice WorkflowListing) :
    validate.validate_workflow_registry listings ⦃ r => Judged listings.val r ⦄ := by
  unfold validate.validate_workflow_registry validate.validate_workflow_registry_loop
  apply loop.spec_decr_nat (fun (i : Std.Usize) => listings.length - i.val)
    (fun i => i.val ≤ listings.length ∧ ∀ l ∈ listings.val.take i.val, Classified l)
  · rintro index ⟨hi, seen⟩
    unfold validate.validate_workflow_registry_loop.body
    dsimp only
    split
    · have hlt : index.val < listings.val.length := by scalar_tac
      step as ⟨listing, hl⟩
      have fault (f : RegistryFault) (h : Names listing index f) : Judged listings.val (.Err f) :=
        ⟨index, hlt, hl ▸ h, seen⟩
      have pass (h : Classified listing) :
          ∀ l ∈ listings.val.take (index.val + 1), Classified l := by
        intro l hm
        rcases (mem_take_succ hlt l).mp hm with old | rfl
        · exact seen l old
        · rwa [← hl]
      split <;> (try split) <;> (try split) <;>
        first
        | (step as ⟨next, hnext⟩
           refine ⟨by scalar_tac, ?_, by scalar_tac⟩
           rw [hnext]
           apply pass
           simp_all [Classified])
        | (simp only [WP.spec_ok]
           apply fault
           first
           | (simp_all [Names]; done)
           | (simp_all [Names]; scalar_tac))
    · have all : listings.val.take index.val = listings.val := List.take_of_length_le (by scalar_tac)
      rw [all] at seen
      simp only [WP.spec_ok]
      exact seen
  · exact ⟨Nat.zero_le _, by simp⟩

/-- 受け入れるのは、どの workflow のファイルも、ちょうど一方の一覧に、見ないものは理由つきであるときだけ。

Quint: models/tooling/main_failure_issue.qnt :: registryAcceptsOnlyClassified -/
theorem registryAcceptsOnlyClassified (listings : Slice WorkflowListing) :
    validate.validate_workflow_registry listings ⦃ r =>
      r = .Ok () ↔ ∀ l ∈ listings.val, Classified l ⦄ := by
  apply WP.spec_mono (validate_spec listings)
  rintro (_ | fault) h
  · exact iff_of_true rfl h
  · obtain ⟨index, hlt, names, _⟩ := h
    simp only [reduceCtorEq, false_iff]
    exact fun all => names.not_classified (all _ (List.getElem_mem hlt))

/-- 拒否は、最初に不備のあるファイルを、その不備の種類で指す。

Quint: models/tooling/main_failure_issue.qnt :: registryNamesTheFault -/
theorem registryNamesTheFault (listings : Slice WorkflowListing) :
    validate.validate_workflow_registry listings ⦃ r => ∀ fault, r = .Err fault →
      ∃ (index : Std.Usize) (h : index.val < listings.val.length),
        Names listings.val[index.val] index fault ∧ ∀ l ∈ listings.val.take index.val, Classified l ⦄ := by
  apply WP.spec_mono (validate_spec listings)
  rintro (_ | fault) h f e
  · simp at e
  · cases e
    exact h

/-! ### 前提を満たす例 -/

/-- 2件までの一覧。 -/
private def short {α : Type} (l : List α) (h : l.length ≤ 2) : Slice α := Slice.from l (by scalar_tac)

private def pushFailed : JobRun := ⟨.MainPush, .Failure, true⟩

private def pushSucceeded : JobRun := ⟨.MainPush, .Success, false⟩

/-- 2件の失敗を記録した一覧。 -/
private def failuresOf (first second : FailureComparison) : alloc.vec.Vec FailureComparison :=
  alloc.vec.Vec.from [first, second] (by simp; scalar_tac)

/-- 先に終わった新しいコミットの成功と、後に終わった同じコミットの成功。どちらの失敗もなくなっている。 -/
private def openIssue : TrackedIssue :=
  ⟨182#u64, true, true, true, false, failuresOf ⟨.Newer, .Earlier⟩ ⟨.Same, .Later⟩⟩

private def recordedIssue : TrackedIssue :=
  ⟨182#u64, false, true, true, true, failuresOf ⟨.Same, .Same⟩ ⟨.Newer, .Later⟩⟩

private def monitored : WorkflowListing := ⟨1#usize, 0#usize, false⟩

private def ignoredWithReason : WorkflowListing := ⟨0#usize, 1#usize, true⟩

private def ignoredWithoutReason : WorkflowListing := ⟨0#usize, 1#usize, false⟩

theorem mem_take_succ_satisfiable : ∃ (l : List Nat) (n : Nat), n < l.length := ⟨[0], 0, by simp⟩

/-- 新しいコミットの成功と、同じコミットの後に終わった成功は、回復と扱う。記録した失敗がない一覧、系統が分かれた失敗が
混ざる一覧、同じコミットで同じ時刻に終わった失敗だけの一覧は、回復と扱わない。 -/
theorem aggregatedRecoversIffAllRecover_satisfiable :
    (∃ failures : Slice FailureComparison, AllRecovered failures.val ∧
      recovery.all_failures_recovered failures ⦃ b => b = true ⦄) ∧
    ∀ failures ∈ [[], [⟨.Newer, .Later⟩, ⟨.Diverged, .Later⟩], [⟨.Same, .Same⟩]], ∃ h : failures.length ≤ 2,
      recovery.all_failures_recovered (short failures h) ⦃ b => b = false ⦄ := by
  refine ⟨?_, ?_⟩
  · have h : AllRecovered (short [⟨.Newer, .Earlier⟩, ⟨.Same, .Later⟩] (by simp)).val := by
      simp [AllRecovered, Recovers, short]
    exact ⟨_, h, WP.spec_mono (aggregatedRecoversIffAllRecover _) fun _ e => e.mpr h⟩
  · intro failures hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> refine ⟨by simp, ?_⟩ <;>
      refine WP.spec_mono (aggregatedRecoversIffAllRecover _) fun b e => ?_ <;>
      simpa [AllRecovered, Recovers, short] using e

/-- 開いた自動の Issue がない失敗は、新しい Issue になる。 -/
theorem createsOnlyWithoutOpenIssue_satisfiable :
    ∃ run issues, (Failed run ∧ ¬Recorded issues.val ∧ ¬HasOpen issues.val) ∧
      decide.decide run issues ⦃ a => a = .CreateIssue ⦄ := by
  have h : Failed pushFailed ∧ ¬Recorded (short [] (by simp)).val ∧ ¬HasOpen (short [] (by simp)).val := by
    simp [Failed, OnMain, pushFailed, Recorded, HasOpen, short]
  exact ⟨_, _, h, WP.spec_mono (createsOnlyWithoutOpenIssue _ _) fun _ e => e.mpr h⟩

/-- 開いた自動の Issue がある失敗は、その Issue への追記になる。 -/
theorem commentsOnOpenIssue_satisfiable :
    ∃ run issues, (Failed run ∧ ¬Recorded issues.val ∧ HasOpen issues.val) ∧
      decide.decide run issues ⦃ a => ∃ n, a = .CommentExisting n ⦄ := by
  have h : Failed pushFailed ∧ ¬Recorded (short [openIssue] (by simp)).val ∧
      HasOpen (short [openIssue] (by simp)).val := by
    simp [Failed, OnMain, pushFailed, Recorded, HasOpen, Tracks, openIssue, short]
  exact ⟨_, _, h, WP.spec_mono (commentsOnOpenIssue _ _) fun _ e => e.mpr h⟩

/-- 記録したすべての失敗がなくなった成功は、Issue を閉じる。`touchesOnlyOpenAutomatedIssue`、`closesOnlyRecovered`、
`recoveryCloses` の前提をすべて満たす。 -/
theorem recoveryCloses_satisfiable :
    ∃ run issues, Recovering run ∧ (∃ i ∈ issues.val, Closable i) ∧
      decide.decide run issues ⦃ a => ∃ n, a = .CloseIssue n ⦄ := by
  have s : Recovering pushSucceeded := by simp [Recovering, Succeeded, OnMain, pushSucceeded]
  have c : ∃ i ∈ (short [openIssue] (by simp)).val, Closable i := by
    simp [Closable, Tracks, AllRecovered, Recovers, openIssue, failuresOf, short]
  exact ⟨_, _, s, c, recoveryCloses _ _ s c⟩

/-- 閉じてよい Issue があっても、同じ試行に同じ名前の失敗がある成功では何もしない。 -/
theorem sameAttemptFailureBlocksRecovery_satisfiable :
    ∃ run issues, Succeeded run ∧ run.same_attempt_failed = true ∧ (∃ i ∈ issues.val, Closable i) ∧
      decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  have c : ∃ i ∈ (short [openIssue] (by simp)).val, Closable i := by
    simp [Closable, Tracks, AllRecovered, Recovers, openIssue, failuresOf, short]
  exact ⟨⟨.MainPush, .Success, true⟩, _, by simp [Succeeded, OnMain], rfl, c,
    sameAttemptFailureBlocksRecovery _ _ rfl rfl⟩

/-- 開いた自動の Issue があっても、飛ばされたジョブ、取り消されたジョブ、main の外の実行では何もしない。 -/
theorem ignoredRunsDoNothing_satisfiable :
    ∀ run ∈ [JobRun.mk .MainPush .Skipped false, ⟨.Schedule, .Cancelled, false⟩, ⟨.Other, .Failure, true⟩],
      (run.trigger = .Other ∨ run.conclusion = .Skipped ∨ run.conclusion = .Cancelled) ∧
        ∃ issues, HasOpen issues.val ∧ decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  intro run hrun
  have h : run.trigger = .Other ∨ run.conclusion = .Skipped ∨ run.conclusion = .Cancelled := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrun
    rcases hrun with rfl | rfl | rfl <;> simp
  exact ⟨h, short [openIssue] (by simp), by simp [HasOpen, Tracks, openIssue, short], ignoredRunsDoNothing _ _ h⟩

/-- 閉じた Issue が記録した実行の失敗が、もう一度届く。 -/
theorem repeatedNotificationDoesNothing_satisfiable :
    ∃ run issues, Failed run ∧ Recorded issues.val ∧ ¬HasOpen issues.val ∧
      decide.decide run issues ⦃ a => a = .NoOp ⦄ := by
  have f : Failed pushFailed := by simp [Failed, OnMain, pushFailed]
  have r : Recorded (short [recordedIssue] (by simp)).val := by simp [Recorded, Tracks, recordedIssue, short]
  exact ⟨_, _, f, r, by simp [HasOpen, recordedIssue, short], repeatedNotificationDoesNothing _ _ f r⟩

/-- 見るものと、理由つきで見ないものだけの一覧は受け入れる。 -/
theorem registryAcceptsOnlyClassified_satisfiable :
    ∃ listings : Slice WorkflowListing, listings.val ≠ [] ∧ (∀ l ∈ listings.val, Classified l) ∧
      validate.validate_workflow_registry listings ⦃ r => r = .Ok () ⦄ := by
  have h : ∀ l ∈ (short [monitored, ignoredWithReason] (by simp)).val, Classified l := by
    simp [Classified, monitored, ignoredWithReason, short]
  exact ⟨_, by simp [short], h, WP.spec_mono (registryAcceptsOnlyClassified _) fun _ e => e.mpr h⟩

/-- 理由のない見ない workflow がある一覧は拒否する。 -/
theorem registryNamesTheFault_satisfiable :
    ∃ listings : Slice WorkflowListing,
      validate.validate_workflow_registry listings ⦃ r => ∃ fault, r = .Err fault ⦄ := by
  refine ⟨short [ignoredWithoutReason] (by simp), WP.spec_mono (registryAcceptsOnlyClassified _) ?_⟩
  rintro (_ | fault) e
  · simp [Classified, ignoredWithoutReason, short] at e
  · exact ⟨fault, rfl⟩

/-- 3種類の不備のどれにも、当てはまる workflow がある。 -/
theorem Names.not_classified_satisfiable :
    (∃ l index, Names l index (.Unclassified index)) ∧ (∃ l index, Names l index (.Duplicated index)) ∧
      ∃ l index, Names l index (.MissingReason index) :=
  ⟨⟨⟨0#usize, 0#usize, false⟩, 0#usize, by simp [Names]⟩, ⟨⟨1#usize, 1#usize, true⟩, 0#usize, by simp [Names]⟩,
    ⟨ignoredWithoutReason, 0#usize, by simp [Names, ignoredWithoutReason]⟩⟩

end fraktory_tool_decision.MainFailureIssue
