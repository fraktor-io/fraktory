// 変異トレースの読込順一意性検査（cargo xtask check-mutant-trace-order）の集計判定の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/mutate_model/trace_order、MBT の driver は
// crates/fraktory-tool-decision/tests/mutate_model_trace_order_mbt.rs、Lean の証明は
// verification/lean/FraktoryVerification/Tooling/MutateModelTraceOrder.lean にある。
//
// 変異の判定（models/tooling/mutate_model.qnt）やシャーディング（models/tooling/mutate_model_shard.qnt）とは
// 状態も入力も共有しないので、独立した極小モデルに置く（docs/aeneas-guide.md）。
module mutate_model_trace_order {
  pure val PART_SAMPLES: Set[int] = Set(0, 1)
  pure val TOTAL_SAMPLES: Set[int] = Set(0, 1, 2, 3, 4)
  pure val VERDICT_LIST_SAMPLES: Set[List[str]] = Set(
    [],
    ["Passed"],
    ["Matched"],
    ["Differs"],
    ["Unreadable"],
    ["Passed", "Matched"],
    ["Matched", "Differs"],
    ["Matched", "Unreadable"],
  )

  pure def decideVerdict(
    uOk: bool,
    total: int,
    passed: int,
    matched: int,
    differs: int,
    unreadable: int
  ): str =
    if (not(uOk)) "UnmutatedFailed"
    else if (total == 0) "NoTraces"
    else if (passed + matched + differs + unreadable != total) "CountMismatch"
    else if (unreadable > 0) "UnreadableTrace"
    else if (differs > 0) "AmbiguousDivergence"
    else if (matched == 0) "NoMatchedTrace"
    else "Unique"

  pure def countKind(xs: List[str], kind: str): int =
    xs.foldl(0, (acc, x) => if (x == kind) acc + 1 else acc)

  pure def decideVerdictListPure(uOk: bool, xs: List[str]): str =
    decideVerdict(
      uOk,
      xs.length(),
      countKind(xs, "Passed"),
      countKind(xs, "Matched"),
      countKind(xs, "Differs"),
      countKind(xs, "Unreadable")
    )

  pure def verdictIsUnique(v: str): bool =
    v == "Unique"

  var unmutated_ok: bool
  var total_traces: int
  var passed_count: int
  var matched_count: int
  var differs_count: int
  var unreadable_count: int
  var verdict: str
  var is_unique: bool

  var list_unmutated_ok: bool
  var list_verdicts: List[str]
  var list_verdict: str
  var list_is_unique: bool

  action init = all {
    unmutated_ok' = false,
    total_traces' = 0,
    passed_count' = 0,
    matched_count' = 0,
    differs_count' = 0,
    unreadable_count' = 0,
    verdict' = "UnmutatedFailed",
    is_unique' = false,
    list_unmutated_ok' = false,
    list_verdicts' = [],
    list_verdict' = "UnmutatedFailed",
    list_is_unique' = false,
  }

  action keepCounts = all {
    unmutated_ok' = unmutated_ok,
    total_traces' = total_traces,
    passed_count' = passed_count,
    matched_count' = matched_count,
    differs_count' = differs_count,
    unreadable_count' = unreadable_count,
    verdict' = verdict,
    is_unique' = is_unique,
  }

  action keepList = all {
    list_unmutated_ok' = list_unmutated_ok,
    list_verdicts' = list_verdicts,
    list_verdict' = list_verdict,
    list_is_unique' = list_is_unique,
  }

  action decideTraceOrder = {
    nondet u_ok = Set(true, false).oneOf()
    nondet passed = PART_SAMPLES.oneOf()
    nondet matched = PART_SAMPLES.oneOf()
    nondet differs = PART_SAMPLES.oneOf()
    nondet unreadable = PART_SAMPLES.oneOf()
    nondet aligned = Set(true, false).oneOf()
    nondet raw_total = TOTAL_SAMPLES.oneOf()
    val total = if (aligned) passed + matched + differs + unreadable else raw_total
    val v = decideVerdict(u_ok, total, passed, matched, differs, unreadable)
    all {
      unmutated_ok' = u_ok,
      total_traces' = total,
      passed_count' = passed,
      matched_count' = matched,
      differs_count' = differs,
      unreadable_count' = unreadable,
      verdict' = v,
      is_unique' = verdictIsUnique(v),
      keepList,
    }
  }

  action decideVerdictList = {
    nondet u_ok = Set(true, false).oneOf()
    nondet verdicts = VERDICT_LIST_SAMPLES.oneOf()
    val v = decideVerdictListPure(u_ok, verdicts)
    all {
      list_unmutated_ok' = u_ok,
      list_verdicts' = verdicts,
      list_verdict' = v,
      list_is_unique' = verdictIsUnique(v),
      keepCounts,
    }
  }

  action step = any { decideTraceOrder, decideVerdictList }

  val uniqueIffAllConditionsHold =
    is_unique iff (
      unmutated_ok and
      total_traces > 0 and
      passed_count + matched_count + differs_count + unreadable_count == total_traces and
      unreadable_count == 0 and
      differs_count == 0 and
      matched_count >= 1
    )

  val verdictIsUniqueMatchesFlag =
    is_unique iff (verdict == "Unique")

  val unmutatedFailedRejects =
    (not(unmutated_ok)) implies (verdict == "UnmutatedFailed")

  val unreadableOrDiffersNeverUnique =
    (unreadable_count > 0 or differs_count > 0) implies (not(is_unique))

  val verdictListUniqueIffEveryTraceValid =
    list_is_unique iff (
      list_unmutated_ok and
      list_verdicts.length() > 0 and
      list_verdicts.foldl(false, (acc, x) => acc or x == "Matched") and
      list_verdicts.foldl(true, (acc, x) => acc and x != "Differs" and x != "Unreadable")
    )

  // keepCounts と keepList は前状態を読むが、各不変条件は一方の変数群だけに依存し
  // 他方の操作で保存されるため、現行 5 条件の検査には 1 手で足りる。
  val mutateModelTraceOrderInvariant = and {
    uniqueIffAllConditionsHold,
    verdictIsUniqueMatchesFlag,
    unmutatedFailedRejects,
    unreadableOrDiffersNeverUnique,
    verdictListUniqueIffEveryTraceValid,
  }
}
