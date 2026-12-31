// Quint のモデルのうち、CI がどれを Apalache で検査するかを選ぶ判断（#252）の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/workflow/quint_changes、
// MBT の driver は crates/fraktory-tool-decision/tests/quint_changes_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/QuintChanges.lean にある。
module quint_changes {
  // モデルは、import するものがすべて前に来る順に並べた一覧の番号で表す。
  type Import = { importer: int, imported: int }
  // infrastructure と unknown_model は、そのような変更があるか。models は、変わったモデルの番号。
  type Changes = { known: bool, infrastructure: bool, unknown_model: bool, models: Set[int] }
  type Imports = { known: bool, edges: Set[Import] }
  type Outcome = { scope: str, reason: str, selected: Set[int] }

  pure val COUNT = 4
  pure val EVENTS = Set("pull_request", "merge_group", "push", "schedule", "workflow_dispatch", "unknown")
  pure val BASES = Set("sha", "empty", "zeros")
  // 前のモデルだけを import する組と、一覧の外と逆向きを含む組。
  pure val ORDERED = tuples(0.to(3), 0.to(3)).filter(p => p._2 < p._1).map(p => { importer: p._1, imported: p._2 })
  pure val ANY_ORDER = tuples(0.to(4), 0.to(1)).map(p => { importer: p._1, imported: p._2 })

  pure val ANOMALIES = Set("changes", "infrastructure", "unknown_model", "out_of_range", "imports", "order")
  // 後ろ、自分、一覧の外を指す import。
  pure val MISPLACED = Set({ importer: 0, imported: 1 }, { importer: 0, imported: 0 }, { importer: COUNT, imported: 0 })

  // 比べられる base があるか。
  pure def isComparable(event: str, base: str, is_commit: bool): bool =
    (event == "pull_request" or event == "merge_group") and base == "sha" and is_commit

  pure def inOrder(edges: Set[Import]): bool =
    edges.forall(e => e.imported < e.importer and e.importer < COUNT)

  // 一覧を前から1回たどれば、間接に import するモデルまで選べる。
  pure def dependents(models: Set[int], edges: Set[Import]): Set[int] =
    [0, 1, 2, 3].foldl(models, (selected, model) =>
      if (edges.exists(e => e.importer == model and selected.contains(e.imported))) selected.union(Set(model))
      else selected)

  pure def full(reason: str): Outcome = { scope: "Full", reason: reason, selected: Set() }

  pure def choose(event: str, base: str, is_commit: bool, changes: Changes, imports: Imports): Outcome =
    if (not(Set("pull_request", "merge_group").contains(event))) full("EventAlwaysRuns")
    else if (base != "sha" or not(is_commit)) full("NoBase")
    else if (not(changes.known)) full("ChangesUnknown")
    else if (changes.infrastructure) full("InfrastructureChanged")
    else if (changes.unknown_model or changes.models.exists(m => m >= COUNT)) full("UnknownModelChanged")
    else if (not(imports.known and inOrder(imports.edges))) full("ImportsUnknown")
    else { scope: "Dependents", reason: "", selected: dependents(changes.models, imports.edges) }

  var run_event: str
  var run_base: str
  var run_is_commit: bool
  var run_changes: Changes
  var run_imports: Imports
  var outcome: Outcome

  action decideWith(event: str, base: str, is_commit: bool, changes: Changes, imports: Imports): bool = all {
    run_event' = event,
    run_base' = base,
    run_is_commit' = is_commit,
    run_changes' = changes,
    run_imports' = imports,
    outcome' = choose(event, base, is_commit, changes, imports),
  }

  action init = all {
    run_event' = "",
    run_base' = "",
    run_is_commit' = false,
    run_changes' = { known: false, infrastructure: false, unknown_model: false, models: Set() },
    run_imports' = { known: false, edges: Set() },
    outcome' = { scope: "", reason: "", selected: Set() },
  }

  // 手は、比べられる base がない、base はあるが異常がある、異常がない、の3つに入力を分ける。入力は重ならないので、
  // 判断の誤りが最初に現れる手は、どのトレースから読んでも1つに決まる。

  // 比べられる base がないとき。ほかの入力は自由に選ぶ。
  action decideIncomparable = {
    nondet event = EVENTS.oneOf()
    nondet base = BASES.oneOf()
    nondet is_commit = (if (isComparable(event, base, true)) Set(false) else Bool).oneOf()
    nondet changes_known = Bool.oneOf()
    nondet infrastructure = Bool.oneOf()
    nondet unknown_model = Bool.oneOf()
    nondet models = 0.to(4).powerset().oneOf()
    nondet imports_known = Bool.oneOf()
    nondet edges = ANY_ORDER.powerset().oneOf()
    decideWith(event, base, is_commit,
      { known: changes_known, infrastructure: infrastructure, unknown_model: unknown_model, models: models },
      { known: imports_known, edges: edges })
  }

  // 比べられる base があり、異常が1つ以上あるとき。異常の重なりもすべて選べるが、乱数の再生でも
  // 後ろの判断まで届くように、半分は異常を1つだけにする。
  action decideComparable = {
    nondet event = Set("pull_request", "merge_group").oneOf()
    nondet anomaly = ANOMALIES.oneOf()
    nondet several = Bool.oneOf()
    nondet others = ANOMALIES.powerset().oneOf()
    nondet misplaced = MISPLACED.oneOf()
    val anomalies = Set(anomaly).union(if (several) others else Set())
    decideWith(event, "sha", true,
      {
        known: not(anomalies.contains("changes")),
        infrastructure: anomalies.contains("infrastructure"),
        unknown_model: anomalies.contains("unknown_model"),
        models: if (anomalies.contains("out_of_range")) Set(0, COUNT) else Set(0),
      },
      {
        known: not(anomalies.contains("imports")),
        edges: Set({ importer: 1, imported: 0 }).union(if (anomalies.contains("order")) Set(misplaced) else Set()),
      })
  }

  // すべて分かっているときに、選ぶモデル。
  action selectModels = {
    nondet event = Set("pull_request", "merge_group").oneOf()
    nondet models = 0.to(3).powerset().oneOf()
    nondet edges = ORDERED.powerset().oneOf()
    decideWith(event, "sha", true,
      { known: true, infrastructure: false, unknown_model: false, models: models },
      { known: true, edges: edges })
  }

  action step = any { decideIncomparable, decideComparable, selectModels }

  // ---------- 不変条件 ----------

  val decided = outcome.scope != ""
  val comparable = isComparable(run_event, run_base, run_is_commit)

  // pull_request と merge_group のほかのイベントは、すべての検査を流す。
  val otherEventsRunAll =
    (decided and run_event != "pull_request" and run_event != "merge_group") implies outcome.scope == "Full"

  // base が空か 0 だけか、コミットでなければ、すべての検査を流す。
  val noBaseRunsAll =
    (decided and (run_base != "sha" or not(run_is_commit))) implies outcome.scope == "Full"

  // 変更の一覧を読めなければ、すべての検査を流す。
  val unknownChangesRunAll = (decided and not(run_changes.known)) implies outcome.scope == "Full"

  // 検査そのものが依存するファイルが変わったら、すべての検査を流す。
  val infrastructureRunsAll = (decided and run_changes.infrastructure) implies outcome.scope == "Full"

  // 検査が届かない .qnt か、一覧の外の番号のモデルが変わったら、すべての検査を流す。
  val unknownModelRunsAll =
    (decided and (run_changes.unknown_model or run_changes.models.exists(m => m > 3))) implies outcome.scope == "Full"

  // import を読めないか、後ろか自分か一覧の外を指す import があれば、すべての検査を流す。
  val unknownImportsRunAll =
    (decided and (not(run_imports.known) or
      run_imports.edges.exists(e => e.imported >= e.importer or e.importer > 3))) implies outcome.scope == "Full"

  // すべて分かっていれば絞る。
  val narrowsOtherwise =
    (comparable and run_changes.known and not(run_changes.infrastructure) and not(run_changes.unknown_model) and
      run_changes.models.forall(m => m <= 3) and run_imports.known and
      run_imports.edges.forall(e => e.imported < e.importer and e.importer <= 3)) implies
      outcome.scope == "Dependents"

  // 変わったモデルは選ばれる。
  val changedModelsSelected =
    outcome.scope == "Dependents" implies run_changes.models.subseteq(outcome.selected)

  // 選ばれたモデルを import するモデルは選ばれる。
  val importersSelected =
    outcome.scope == "Dependents" implies
      run_imports.edges.forall(e => outcome.selected.contains(e.imported) implies outcome.selected.contains(e.importer))

  // 選ばれるのは、変わったモデルか、選ばれたモデルを import するモデルだけ。import は前だけを指すので、たどると変わったモデルに着く。
  val selectsOnlyDependents =
    outcome.scope == "Dependents" implies
      outcome.selected.forall(m => run_changes.models.contains(m) or
        run_imports.edges.exists(e => e.importer == m and outcome.selected.contains(e.imported)))

  // モデルが変わっていなければ、1つも選ばない。
  val noModelChangeSelectsNone =
    (outcome.scope == "Dependents" and run_changes.models == Set()) implies outcome.selected == Set()

  val quintChangesInvariant = and {
    otherEventsRunAll,
    noBaseRunsAll,
    unknownChangesRunAll,
    infrastructureRunsAll,
    unknownModelRunsAll,
    unknownImportsRunAll,
    narrowsOtherwise,
    changedModelsSelected,
    importersSelected,
    selectsOnlyDependents,
    noModelChangeSelectsNone,
  }
}
