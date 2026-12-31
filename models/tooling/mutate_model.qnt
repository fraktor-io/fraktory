// .qnt の変異検査（cargo xtask mutate-model と cargo xtask mutate-model-changes）の判断の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/mutate_model、MBT の driver は
// crates/fraktory-tool-decision/tests/mutate_model_mbt.rs、Lean の証明は
// verification/lean/FraktoryVerification/Tooling/MutateModel.lean にある。
// 原典は #73 で xtask に移す前の scripts/mutate-model.mjs と scripts/mutate-model-changes.sh（main の 2129f36）で、
// 行番号はその版を指す。
//
// - 変異を「拒否できた」と数える判定（mutate-model.mjs:229-248 の judge と sameSet）
// - 判定器の自己検査の対照（mutate-model.mjs:275-300 の対照1、1b、2）
// - 置き換え元の文字列がちょうど1か所に当たることの確認（mutate-model.mjs:43-61）
// - quint-connect の出力から、最初に食い違った action と項目を読む処理（mutate-model.mjs:200-215 の firstMismatch）
// - 変更のあったファイルから、CI で変異検査を走らせるかを決める処理（mutate-model-changes.sh）
//
// Quint は文字列を等しいかしか比べられないので、置き換えの元の文、cargo test の出力、変更したファイルのパスは、
// 綴りから答えへの表で持つ。driver は綴りを Rust の判断の関数に渡し、その結果をこの状態と照合する
// （models/tooling/gate.qnt と同じ仕組み）。
module mutate_model {
  // ---------- 変異の判定 ----------

  // 変異の定義の不変条件、状態の項目、action。項目には driver の変換の失敗を表す parse を加える。
  pure val INVARIANTS: List[str] = ["invA", "invB", "invC"]
  pure val PARSE_ITEM = "parse"
  pure val ITEMS: List[str] = ["fieldA", "fieldB", PARSE_ITEM]
  pure val ACTIONS: Set[str] = Set("init", "actA", "actB")
  // cargo test の出力に現れうるが、定義に無い名前。
  pure val UNKNOWN_NAME = "unknownName"

  // 宣言する不変条件の並び。重なりを含む並びは、観測した集合とけっして一致しない（mjs の sameSet は並べ替えて比べる）。
  pure val DECLARED_LISTS: Set[List[str]] = Set(
    [],
    ["invA"],
    ["invB"],
    ["invA", "invB"],
    ["invB", "invA"],
    ["invA", "invB", "invC"],
    ["invA", "invA"],
  )
  // 並びの要素の集合。
  pure def setOf(names: List[str]): Set[str] = names.foldl(Set(), (found, name) => found.union(Set(name)))

  pure val VIOLATED_SETS: Set[Set[str]] = Set(
    Set(),
    Set("invA"),
    Set("invB"),
    Set("invC"),
    Set("invA", "invB"),
    Set("invA", "invC"),
    Set("invB", "invC"),
    Set("invA", "invB", "invC"),
  )

  pure val MBT_KINDS: Set[str] = Set("passed", "unreadable", "diverged")
  pure val MBT_VERDICTS: Set[str] = Set("", "Matched", "Passed", "Unreadable", "Differs")

  // 宣言の並びに name が現れる回数。
  pure def countIn(declaredList: List[str], name: str): int =
    declaredList.foldl(0, (n, d) => if (d == name) n + 1 else n)

  // mjs の sameSet。不変条件ごとに、宣言に現れる回数と、観測で違反した（1）かしない（0）かが一致する。
  // 宣言は INVARIANTS の名前だけを持つ（定義を読むときに確かめる）。
  pure def invariantsMatch(declaredList: List[str], violatedSet: Set[str]): bool =
    setOf(INVARIANTS).forall(name => countIn(declaredList, name) == (if (violatedSet.contains(name)) 1 else 0))

  // mjs の judge の MBT の部分。
  pure def mbtVerdict(kind: str, observedAction: str, observedItem: str, expectAction: str, expectItem: str): str =
    if (kind == "passed") "Passed"
    else if (kind == "unreadable") "Unreadable"
    else if (observedAction == expectAction and observedItem == expectItem) "Matched"
    else "Differs"

  pure def rejectedBy(
    declaredList: List[str], violatedSet: Set[str], kind: str, observedAction: str, observedItem: str,
    expectAction: str, expectItem: str
  ): bool =
    invariantsMatch(declaredList, violatedSet) and
      mbtVerdict(kind, observedAction, observedItem, expectAction, expectItem) == "Matched"

  // 対照1。項目の並びで、宣言の項目と違う最初の項目。
  pure def otherItem(declaredItem: str): str = ITEMS.select(candidate => candidate != declaredItem)[0]

  // 直前に判定した変異の宣言と観測。照合はしない（driver は action の引数として受け取る）。不変条件が入力を見るために持つ。
  var declared: List[str]
  var violated: Set[str]
  var mbt_kind: str
  var mbt_action: str
  var mbt_item: str
  var expect_action: str
  var expect_item: str
  // 直前に判定した変異の結果。まだ判定していなければ invariants_match は false、mbt_verdict は ""。
  var invariants_match: bool
  var mbt_verdict: str
  var rejected: bool
  // 同じ観測で、宣言を対照に替えたときに「拒否できた」と判定されるか。
  // 対照1は項目を別の項目に、対照1b は parse を状態の最初の項目に、対照2 は宣言の最初の不変条件を抜く。
  // 対照1b と対照2 は、当てはまらない変異（項目が parse でない、宣言が空）では false。
  var control_item_rejected: bool
  var control_parse_rejected: bool
  var control_drop_rejected: bool

  // ---------- 置き換え元の文字列 ----------

  // 置き換え元の文と置き換え元の文字列 -> 重ならずに当たる回数。
  pure val SOURCES: str -> (str -> int) = Map(
    "| House => StackManagerLoop | Box => Codergen" -> Map(
      "| House => StackManagerLoop" -> 1,
      "| Box => Codergen" -> 1,
      "=>" -> 2,
      "| House => Tool" -> 0,
      "" -> 0,
    ),
    "aaaa" -> Map("aa" -> 2, "aaa" -> 1, "aaaaa" -> 0, "a" -> 4, "" -> 0),
    "match match" -> Map("match" -> 2, "match match" -> 1, "h m" -> 1, "" -> 0),
    "" -> Map("a" -> 0, "" -> 0),
  )

  // 置き換えられるか。空の置き換え元と、ちょうど1か所でない置き換え元は、定義の誤りとして弾く。
  var replace_count: int
  var replace_ok: bool
  var replace_empty: bool

  // ---------- cargo test の出力 ----------

  // 出力の行 -> 最初に食い違った action と項目（見つからなければ found が false で、action と item は ""）。
  // quint-connect 0.1.2 は、食い違いの見出しの後に、仕様の状態を - の行、実装の状態を + の行に置いた統一 diff を書く。
  // driver の変換の失敗は、エラーの文の目印 `driver parse failed: action=<action> ` で表す。
  pure val HEADING = "Specification and implementation states diverge"
  pure val OUTPUTS: List[str] -> { found: bool, name: str, item: str } = Map(
    [] -> { found: false, name: "", item: "" },
    ["test result: FAILED"] -> { found: false, name: "", item: "" },
    ["Action taken: actA", "Next state:", HEADING, "--- specification", "+++ implementation", "@@ -1,3 +1,3 @@",
      " State {", "-    fieldA: 1,", "+    fieldA: 2,", "     fieldB: 0,", " }"]
      -> { found: true, name: "actA", item: "fieldA" },
    ["Action taken: actA", "Action taken: actB", HEADING, " State {", "     fieldA: 1,", "-    fieldB: 1,",
      "+    fieldB: 2,", " }"]
      -> { found: true, name: "actB", item: "fieldB" },
    // 見出しの後の Action taken は、食い違った action ではない。
    ["Action taken: actA", HEADING, "-    fieldB: 1,", "Action taken: actB"]
      -> { found: true, name: "actA", item: "fieldB" },
    // 見出しより前に目印があれば、変換の失敗が先に起きた。
    ["Error: driver parse failed: action=actB Shape::parse(x)", "Action taken: actA", HEADING, "-    fieldA: 1,"]
      -> { found: true, name: "actB", item: "parse" },
    ["driver parse failed: action=actA x"] -> { found: true, name: "actA", item: "parse" },
    // 見出しより後の目印は見ない。
    ["Action taken: actA", HEADING, "-    fieldA: 1,", "driver parse failed: action=actB x"]
      -> { found: true, name: "actA", item: "fieldA" },
    // 目印の action の後に空白が無ければ、目印ではない。
    ["driver parse failed: action=actA"] -> { found: false, name: "", item: "" },
    // 見出しの前に Action taken が無いか、見出しの後に - の項目の行が無ければ、読めない。
    [HEADING, "-    fieldA: 1,"] -> { found: false, name: "", item: "" },
    ["Action taken: actA", HEADING, "+    fieldA: 2,"] -> { found: false, name: "", item: "" },
    ["Action taken: actA", HEADING, "--- specification", "-    1fieldA: 1,", "-    fieldB: 1,"]
      -> { found: true, name: "actA", item: "fieldB" },
    // - と項目の名前の間の空白は、改行を越えてもよい（mjs の \s）。
    ["Action taken: actA", HEADING, "-", "  fieldA: 1,"] -> { found: true, name: "actA", item: "fieldA" },
    ["Action taken: unknownName", HEADING, "-    unknownName: 1,"]
      -> { found: true, name: "unknownName", item: "unknownName" },
  )

  var mismatch_found: bool
  var mismatch_action: str
  var mismatch_item: str

  // ---------- CI で変異検査を走らせるか ----------

  pure val EVENTS: Set[str] = Set("pull_request", "merge_group", "push", "workflow_dispatch", "schedule")
  // base の綴り -> 名指しているか（空でも、0 だけでもない）。
  pure val BASES: str -> bool = Map(
    "" -> false,
    "0000000000000000000000000000000000000000" -> false,
    "0" -> false,
    "2129f3626b17503c34818c30cc111e7adde84080" -> true,
    "0a" -> true,
  )

  // 変更したファイルの綴り -> パスの部分の列、変わったら変異検査を走らせるべきか。
  // required は標本ごとに手で書いた期待値で、relevant、RELEVANT、TARGETS から求めない。
  type ChangedPath = { parts: List[str], required: bool }
  pure val PATHS: str -> ChangedPath = Map(
    "models/attractor/value_rules.qnt"
      -> { parts: ["models", "attractor", "value_rules.qnt"], required: true },
    "crates/fraktory-tool-decision/src/workflow/checkout.rs"
      -> { parts: ["crates", "fraktory-tool-decision", "src", "workflow", "checkout.rs"], required: false },
    "models" -> { parts: ["models"], required: false },
    "modelsx/a.qnt" -> { parts: ["modelsx", "a.qnt"], required: false },
    "other/extra.mutants.json" -> { parts: ["other", "extra.mutants.json"], required: false },
    "x.mutants.json" -> { parts: ["x.mutants.json"], required: false },
    "x.mutants.jsonx" -> { parts: ["x.mutants.jsonx"], required: false },
    "docs/testing.md" -> { parts: ["docs", "testing.md"], required: false },
    "README.md" -> { parts: ["README.md"], required: false },
    "scripts/mutate-model-changes.sh"
      -> { parts: ["scripts", "mutate-model-changes.sh"], required: true },
    "scripts/verify-lean.sh" -> { parts: ["scripts", "verify-lean.sh"], required: false },
    "crates/fraktory-domain/src/attractor/timeout.rs"
      -> { parts: ["crates", "fraktory-domain", "src", "attractor", "timeout.rs"], required: true },
    "crates/fraktory-domain/src/attractor.rs"
      -> { parts: ["crates", "fraktory-domain", "src", "attractor.rs"], required: true },
    "crates/fraktory-domain/src/lib.rs"
      -> { parts: ["crates", "fraktory-domain", "src", "lib.rs"], required: true },
    "crates/fraktory-tool-decision/src/mutate_model/judge.rs"
      -> { parts: ["crates", "fraktory-tool-decision", "src", "mutate_model", "judge.rs"], required: true },
    "crates/fraktory-tool-decision/src/commit_message.rs"
      -> { parts: ["crates", "fraktory-tool-decision", "src", "commit_message.rs"], required: false },
    "xtask/src/mutate_model.rs" -> { parts: ["xtask", "src", "mutate_model.rs"], required: true },
    "xtask/src/mutate_model/changes.rs"
      -> { parts: ["xtask", "src", "mutate_model", "changes.rs"], required: true },
    "xtask/src/quint_lean.rs" -> { parts: ["xtask", "src", "quint_lean.rs"], required: true },
    "xtask/src/main.rs" -> { parts: ["xtask", "src", "main.rs"], required: true },
    "crates/quint-lean/src/json.rs"
      -> { parts: ["crates", "quint-lean", "src", "json.rs"], required: true },
    "crates/fraktory-tool-decision/src/mutate_model/changes/decide.rs"
      -> { parts: ["crates", "fraktory-tool-decision", "src", "mutate_model", "changes", "decide.rs"], required: true },
    "xtask/src/merge_pr.rs" -> { parts: ["xtask", "src", "merge_pr.rs"], required: false },
    ".github/workflows/ci.yml" -> { parts: [".github", "workflows", "ci.yml"], required: true },
    ".github/workflows/main-pr-ci.yml"
      -> { parts: [".github", "workflows", "main-pr-ci.yml"], required: false },
    "mise.toml" -> { parts: ["mise.toml"], required: true },
  )

  // 変異検査に関係するパス。パスがこれと同じか、これの下にあれば関係する（git の pathspec と同じ）。
  pure val RELEVANT: Set[List[str]] = Set(
    ["crates", "fraktory-domain", "src", "lib.rs"],
    ["scripts", "mutate-model-changes.sh"],
    ["xtask", "src", "mutate_model.rs"],
    ["xtask", "src", "mutate_model"],
    ["xtask", "src", "quint_lean.rs"],
    ["xtask", "src", "main.rs"],
    ["crates", "quint-lean", "src"],
    [".github", "workflows", "ci.yml"],
    [".github", "actions", "quint-evaluator"],
    ["mise.toml"],
  )

  // 定義から渡すパスの標本。共通の道具と区別する。
  pure val TARGETS: Set[List[str]] = Set(
    ["models", "attractor", "value_rules.qnt"],
    ["crates", "fraktory-domain", "src", "attractor.rs"],
    ["crates", "fraktory-domain", "src", "attractor"],
    ["crates", "fraktory-tool-decision", "src", "mutate_model"],
  )
  pure val WORKFLOW = Set(["crates", "fraktory-tool-decision", "src", "workflow"])

  pure val CHANGE_SETS: Set[Set[str]] = Set(
    Set(),
    Set("docs/testing.md", "README.md"),
    Set("scripts/verify-lean.sh", "crates/fraktory-domain/src/lib.rs", "crates/fraktory-tool-decision/src/commit_message.rs",
      ".github/workflows/main-pr-ci.yml", "xtask/src/merge_pr.rs", "modelsx/a.qnt", "x.mutants.jsonx"),
    Set("models/attractor/value_rules.qnt"),
    Set("models"),
    Set("README.md", "crates/fraktory-tool-decision/src/workflow/checkout.rs"),
    Set("other/extra.mutants.json"),
    Set("x.mutants.json", "README.md"),
    Set("scripts/mutate-model-changes.sh"),
    Set("crates/fraktory-domain/src/attractor/timeout.rs"),
    Set("crates/fraktory-domain/src/attractor.rs"),
    Set("crates/fraktory-tool-decision/src/mutate_model/judge.rs"),
    Set("xtask/src/mutate_model.rs", "docs/testing.md"),
    Set("xtask/src/mutate_model/changes.rs"),
    Set("xtask/src/quint_lean.rs"),
    Set("xtask/src/main.rs"),
    Set("crates/quint-lean/src/json.rs"),
    Set("crates/fraktory-tool-decision/src/mutate_model/changes/decide.rs"),
    Set(".github/workflows/ci.yml"),
    Set("mise.toml"),
  )

  pure def isPrefix(prefix: List[str], l: List[str]): bool =
    prefix.length() <= l.length() and prefix.indices().forall(i => prefix[i] == l[i])

  pure def relevant(p: ChangedPath, targets: Set[List[str]]): bool = RELEVANT.union(targets).exists(r => isPrefix(r, p.parts))

  pure def alwaysRuns(event: str): bool = event != "pull_request"

  // mutate-model-changes.sh の判断。走らせるかと、その理由。理由の名前は Rust の mutate_model::changes::Reason の名前と同じ。
  pure def changesDecision(event: str, base: str, baseIsCommit: bool, changed: Set[str], targets: Set[List[str]]): (bool, str) =
    if (alwaysRuns(event)) (true, "EventAlwaysRuns")
    else if (not(BASES.get(base)) or not(baseIsCommit)) (true, "NoBase")
    else if (changed.exists(path => relevant(PATHS.get(path), targets))) (true, "Changed")
    else (false, "Unchanged")

  // 直前の判断の入力（照合しない）と結果。まだ判断していなければ changes_reason は ""。
  var changes_event: str
  var changes_base_named: bool
  var changes_base_is_commit: bool
  var changes_required: bool
  var changes_relevant: bool
  // 2件目は workflow だけを対象にし、共通変更のときは両方を選ぶ。
  var workflow_selected: bool
  var workflow_required: bool
  var changes_run: bool
  var changes_reason: str

  // ---------- 動的シャーディングと Anti-skip ゲート ----------

  pure val SHARD_MAX = 16
  pure val SHARD_WEIGHT_SAMPLES: Set[List[int]] = Set(
    [],
    [5],
    [4, 4, 4],
    [3, 7, 7],
  )
  pure val SHARD_REQUESTED_SAMPLES: Set[int] = Set(0, 1, 2, 4)
  pure val SHARD_GATE_RESULTS: Set[str] = Set("success", "failure", "cancelled", "skipped", "")
  pure val SHARD_GATE_COUNTS: Set[int] = Set(0, 2)

  pure def effectiveShardCount(itemCount: int, requested: int): int =
    if (itemCount <= 0 or requested <= 0) 0
    else (
      val capped = if (requested > SHARD_MAX) SHARD_MAX else requested
      if (itemCount < capped) itemCount else capped
    )

  // 小標本に対する重み付き LPT 割当（同重みは元の添字昇順、同負荷はシャード番号昇順）と
  // シャード 0 の元のソート順列挙の参照表。Apalache の SMT 展開を抑えつつ、MBT で実関数と照合する。
  pure val SHARD_LPT_TABLE: (List[int], int) -> { assign: List[int], zero: List[int] } = Map(
    ([], 0) -> { assign: [], zero: [] },
    ([], 1) -> { assign: [], zero: [] },
    ([], 2) -> { assign: [], zero: [] },
    ([], 4) -> { assign: [], zero: [] },
    ([5], 0) -> { assign: [], zero: [] },
    ([5], 1) -> { assign: [0], zero: [0] },
    ([5], 2) -> { assign: [0], zero: [0] },
    ([5], 4) -> { assign: [0], zero: [0] },
    ([4, 4, 4], 0) -> { assign: [], zero: [] },
    ([4, 4, 4], 1) -> { assign: [0, 0, 0], zero: [0, 1, 2] },
    ([4, 4, 4], 2) -> { assign: [0, 1, 0], zero: [0, 2] },
    ([4, 4, 4], 4) -> { assign: [0, 1, 2], zero: [0] },
    ([3, 7, 7], 0) -> { assign: [], zero: [] },
    ([3, 7, 7], 1) -> { assign: [0, 0, 0], zero: [0, 1, 2] },
    ([3, 7, 7], 2) -> { assign: [0, 0, 1], zero: [0, 1] },
    ([3, 7, 7], 4) -> { assign: [2, 0, 1], zero: [1] },
  )

  pure def isStrictlyIncreasing(xs: List[int]): bool =
    [0, 1, 2].foldl(true, (ok, i) => ok and (i + 1 >= xs.length() or xs[i] < xs[i + 1]))

  pure def shardGatePasses(planResult: str, shardCount: int, shardsResult: str): bool =
    planResult == "success" and shardCount > 0 and shardsResult == "success"

  var shard_weights: List[int]
  var shard_requested: int
  var shard_effective: int
  var shard_assignments: List[int]
  var shard_zero_items: List[int]
  var shard_plan_result: str
  var shard_gate_count: int
  var shard_shards_result: str
  var shard_gate_passes: bool

  action init = all {
    declared' = [],
    violated' = Set(),
    mbt_kind' = "passed",
    mbt_action' = "",
    mbt_item' = "",
    expect_action' = "init",
    expect_item' = PARSE_ITEM,
    invariants_match' = false,
    mbt_verdict' = "",
    rejected' = false,
    control_item_rejected' = false,
    control_parse_rejected' = false,
    control_drop_rejected' = false,
    replace_count' = 0,
    replace_ok' = false,
    replace_empty' = false,
    mismatch_found' = false,
    mismatch_action' = "",
    mismatch_item' = "",
    changes_event' = "",
    changes_base_named' = false,
    changes_base_is_commit' = false,
    changes_required' = false,
    changes_relevant' = false,
    workflow_selected' = true,
    workflow_required' = false,
    changes_run' = true,
    changes_reason' = "",
    shard_weights' = [],
    shard_requested' = 0,
    shard_effective' = 0,
    shard_assignments' = [],
    shard_zero_items' = [],
    shard_plan_result' = "",
    shard_gate_count' = 0,
    shard_shards_result' = "",
    shard_gate_passes' = false,
  }

  action keepShard = all {
    shard_weights' = shard_weights,
    shard_requested' = shard_requested,
    shard_effective' = shard_effective,
    shard_assignments' = shard_assignments,
    shard_zero_items' = shard_zero_items,
  }
  action keepShardGate = all {
    shard_plan_result' = shard_plan_result,
    shard_gate_count' = shard_gate_count,
    shard_shards_result' = shard_shards_result,
    shard_gate_passes' = shard_gate_passes,
  }

  action keepReplace = all { replace_count' = replace_count, replace_ok' = replace_ok, replace_empty' = replace_empty }
  action keepMismatch = all {
    mismatch_found' = mismatch_found,
    mismatch_action' = mismatch_action,
    mismatch_item' = mismatch_item,
  }
  action keepChanges = all {
    changes_event' = changes_event,
    changes_base_named' = changes_base_named,
    changes_base_is_commit' = changes_base_is_commit,
    changes_required' = changes_required,
    changes_relevant' = changes_relevant,
    workflow_selected' = workflow_selected,
    workflow_required' = workflow_required,
    changes_run' = changes_run,
    changes_reason' = changes_reason,
  }
  action keepJudge = all {
    declared' = declared,
    violated' = violated,
    mbt_kind' = mbt_kind,
    mbt_action' = mbt_action,
    mbt_item' = mbt_item,
    expect_action' = expect_action,
    expect_item' = expect_item,
    invariants_match' = invariants_match,
    mbt_verdict' = mbt_verdict,
    rejected' = rejected,
    control_item_rejected' = control_item_rejected,
    control_parse_rejected' = control_parse_rejected,
    control_drop_rejected' = control_drop_rejected,
  }

  // 変異を1つ判定する。観測が宣言と一致する場合を、一致しない場合と同じくらい選ぶ。どれも一様に選ぶと、
  // 拒否できる組はほとんど選ばれない。
  action judgeMutant = {
    nondet declared_list = DECLARED_LISTS.oneOf()
    nondet expect_action_pick = ACTIONS.oneOf()
    nondet expect_item_pick = setOf(ITEMS).oneOf()
    nondet invariants_agree = Set(true, false).oneOf()
    nondet violated_pick = (if (invariants_agree) Set(setOf(declared_list)) else VIOLATED_SETS).oneOf()
    nondet kind = MBT_KINDS.oneOf()
    nondet mbt_agree = Set(true, false).oneOf()
    nondet action_pick = (if (mbt_agree) Set(expect_action_pick) else ACTIONS.union(Set(UNKNOWN_NAME))).oneOf()
    nondet item_pick = (if (mbt_agree) Set(expect_item_pick) else setOf(ITEMS).union(Set(UNKNOWN_NAME))).oneOf()
    // quint-connect は、使わない引数でも nondet の名前で driver に渡す。passed と unreadable では action と項目を見ない。
    val judged = rejectedBy(declared_list, violated_pick, kind, action_pick, item_pick, expect_action_pick, expect_item_pick)
    all {
      declared' = declared_list,
      violated' = violated_pick,
      mbt_kind' = kind,
      mbt_action' = action_pick,
      mbt_item' = item_pick,
      expect_action' = expect_action_pick,
      expect_item' = expect_item_pick,
      invariants_match' = invariantsMatch(declared_list, violated_pick),
      mbt_verdict' = mbtVerdict(kind, action_pick, item_pick, expect_action_pick, expect_item_pick),
      rejected' = judged,
      control_item_rejected' =
        rejectedBy(declared_list, violated_pick, kind, action_pick, item_pick, expect_action_pick, otherItem(expect_item_pick)),
      control_parse_rejected' = (expect_item_pick == PARSE_ITEM and
        rejectedBy(declared_list, violated_pick, kind, action_pick, item_pick, expect_action_pick, ITEMS[0])),
      control_drop_rejected' = if (declared_list.length() > 0)
        rejectedBy(declared_list.slice(1, declared_list.length()), violated_pick, kind, action_pick, item_pick,
          expect_action_pick, expect_item_pick)
        else false,
      keepReplace,
      keepMismatch,
      keepChanges,
      keepShard,
      keepShardGate,
    }
  }

  action checkReplacement = {
    nondet source = SOURCES.keys().oneOf()
    nondet from = SOURCES.get(source).keys().oneOf()
    val count = SOURCES.get(source).get(from)
    all {
      replace_count' = if (from == "") 0 else count,
      replace_empty' = from == "",
      replace_ok' = (from != "" and count == 1),
      keepJudge,
      keepMismatch,
      keepChanges,
      keepShard,
      keepShardGate,
    }
  }

  action readOutput = {
    nondet output = OUTPUTS.keys().oneOf()
    val read = OUTPUTS.get(output)
    all {
      mismatch_found' = read.found,
      mismatch_action' = read.name,
      mismatch_item' = read.item,
      keepJudge,
      keepReplace,
      keepChanges,
      keepShard,
      keepShardGate,
    }
  }

  // 変更を見て決まる場合（pull_request で、比べられる base がある）を、ほかの場合と同じくらい選ぶ。
  // どれも一様に選ぶと、固定の種の MBT が、変更を見て決まる標本にほとんど届かない。
  action decideChanges = {
    nondet comparable = Set(true, false).oneOf()
    nondet event = (if (comparable) EVENTS.filter(e => not(alwaysRuns(e))) else EVENTS).oneOf()
    nondet base = (if (comparable) BASES.keys().filter(b => BASES.get(b)) else BASES.keys()).oneOf()
    nondet base_is_commit = (if (comparable) Set(true) else Set(true, false)).oneOf()
    nondet changed = CHANGE_SETS.oneOf()
    val result = changesDecision(event, base, base_is_commit, changed, TARGETS)
    val workflow = changesDecision(event, base, base_is_commit, changed, WORKFLOW)
    all {
      changes_event' = event,
      changes_base_named' = BASES.get(base),
      changes_base_is_commit' = base_is_commit,
      // 判定式（relevant）を使わず、標本に手で書いた期待値から求める。
      changes_required' = changed.exists(path => PATHS.get(path).required),
      changes_relevant' = changed.exists(path => relevant(PATHS.get(path), TARGETS)),
      workflow_selected' = workflow._1,
      workflow_required' = changed.exists(path => Set("crates/fraktory-tool-decision/src/workflow/checkout.rs",
        "crates/fraktory-domain/src/lib.rs", "mise.toml", "scripts/mutate-model-changes.sh", "xtask/src/mutate_model.rs",
        "xtask/src/mutate_model/changes.rs", "xtask/src/quint_lean.rs", "xtask/src/main.rs", "crates/quint-lean/src/json.rs",
        ".github/workflows/ci.yml").contains(path)),
      changes_run' = result._1,
      changes_reason' = result._2,
      keepJudge,
      keepReplace,
      keepMismatch,
      keepShard,
      keepShardGate,
    }
  }

  action decideShard = {
    nondet weights = SHARD_WEIGHT_SAMPLES.oneOf()
    nondet requested = SHARD_REQUESTED_SAMPLES.oneOf()
    val eff = effectiveShardCount(weights.length(), requested)
    val plan = SHARD_LPT_TABLE.get((weights, requested))
    all {
      shard_weights' = weights,
      shard_requested' = requested,
      shard_effective' = eff,
      shard_assignments' = plan.assign,
      shard_zero_items' = plan.zero,
      keepJudge,
      keepReplace,
      keepMismatch,
      keepChanges,
      keepShardGate,
    }
  }

  action decideShardGate = {
    nondet plan_ok = Set(true, false).oneOf()
    nondet plan_result = (if (plan_ok) Set("success") else SHARD_GATE_RESULTS).oneOf()
    nondet shard_count = SHARD_GATE_COUNTS.oneOf()
    nondet shards_result = SHARD_GATE_RESULTS.oneOf()
    all {
      shard_plan_result' = plan_result,
      shard_gate_count' = shard_count,
      shard_shards_result' = shards_result,
      shard_gate_passes' = shardGatePasses(plan_result, shard_count, shards_result),
      keepJudge,
      keepReplace,
      keepMismatch,
      keepChanges,
      keepShard,
    }
  }

  action step = any { judgeMutant, checkReplacement, readOutput, decideChanges, decideShard, decideShardGate }

  // 宣言の並びが観測の集合と、重なりも含めて一致する。judge の式（不変条件ごとの回数）と同じ式で書かない。
  // 変異が judge に当たったときに、ここが巻き込まれないようにするため。
  pure def sameInvariants(declaredList: List[str], violatedSet: Set[str]): bool =
    declaredList.length() == violatedSet.size() and setOf(declaredList) == violatedSet

  // 違反した不変条件の集合が宣言と一致しなければ、拒否できたと数えない。
  val rejectedNeedsSameInvariants = rejected implies sameInvariants(declared, violated)

  // MBT が失敗し、最初に食い違った action と項目が宣言と一致しなければ、拒否できたと数えない。
  val rejectedNeedsMbtMismatch =
    rejected implies (mbt_kind == "diverged" and mbt_action == expect_action and mbt_item == expect_item)

  // 違反の集合と MBT の食い違いがどちらも宣言と一致すれば、拒否できたと数える。判定が「拒否しない」に退化していない。
  val matchingMutantIsRejected =
    (mbt_verdict != "" and sameInvariants(declared, violated) and mbt_kind == "diverged" and
      mbt_action == expect_action and mbt_item == expect_item) implies rejected

  // 拒否できた変異の観測で、宣言だけを対照に替えると、拒否できたと判定されない。対照は宣言を必ず替えるので、
  // 宣言を見ない判定（「落ちれば拒否」）はここで見つかる。
  val controlsAreNotRejected =
    rejected implies not(control_item_rejected or control_parse_rejected or control_drop_rejected)

  // 置き換えられるのは、空でない置き換え元がちょうど1か所に当たるときだけ。
  val replacementHitsExactlyOnce = replace_ok implies (not(replace_empty) and replace_count == 1)

  // pull_request のほかは、変更に関係なく走らせる。
  val otherEventsAlwaysRun =
    (changes_reason != "" and not(changes_event == "pull_request")) implies changes_run

  // 比べられる base が無ければ走らせる。
  val noBaseRuns = (changes_reason != "" and not(changes_base_named and changes_base_is_commit)) implies changes_run

  // 走らせるべきと手で書いた標本が変わっていれば、必ず走らせる。
  val requiredChangeRuns = changes_required implies changes_run

  // 飛ばすのは、関係するファイルが1つも変わっていないときだけ。
  val skipNeedsNoRelevantChange = not(changes_run) implies not(changes_relevant)

  // pull_request で、比べられる base があり、関係するファイルが変わっていなければ飛ばす。
  // 判定が「いつも走らせる」に退化していない。
  val unchangedPullRequestSkips =
    (changes_reason != "" and (changes_event == "pull_request") and
      changes_base_named and changes_base_is_commit and not(changes_relevant)) implies not(changes_run)

  val relatedDefinitionsRun =
    (workflow_required or changes_event != "pull_request" or not(changes_base_named and changes_base_is_commit))
      implies workflow_selected

  val shardPartitionAndOrderValid =
    if (shard_weights.length() == 0 or shard_requested == 0) (
      shard_effective == 0 and shard_assignments == [] and shard_zero_items == []
    ) else (
      shard_effective == (if (shard_weights.length() < shard_requested) shard_weights.length() else shard_requested) and
      shard_assignments.length() == shard_weights.length() and
      [0, 1, 2].foldl(true, (ok, i) =>
        ok and (i >= shard_weights.length() or (0 <= shard_assignments[i] and shard_assignments[i] < shard_effective))
      ) and
      isStrictlyIncreasing(shard_zero_items) and
      [0, 1, 2].foldl(true, (ok, k) =>
        ok and (k >= shard_zero_items.length() or (
          0 <= shard_zero_items[k] and shard_zero_items[k] < shard_weights.length() and
            shard_assignments[shard_zero_items[k]] == 0
        ))
      )
    )

  val shardGateAntiSkip =
    shard_gate_passes iff (shard_plan_result == "success" and shard_gate_count > 0 and shard_shards_result == "success")

  val mutateModelInvariant = and {
    rejectedNeedsSameInvariants,
    rejectedNeedsMbtMismatch,
    matchingMutantIsRejected,
    controlsAreNotRejected,
    replacementHitsExactlyOnce,
    otherEventsAlwaysRun,
    noBaseRuns,
    requiredChangeRuns,
    relatedDefinitionsRun,
    skipNeedsNoRelevantChange,
    unchangedPullRequestSkips,
    shardPartitionAndOrderValid,
    shardGateAntiSkip,
  }

  pure val NAMES: Set[str] = ACTIONS.union(setOf(ITEMS)).union(Set("", UNKNOWN_NAME))
  pure val CHANGES_REASONS: Set[str] = Set("", "EventAlwaysRuns", "NoBase", "Changed", "Unchanged")
  pure val SHARD_ASSIGNMENTS_DOMAIN: Set[List[int]] =
    SHARD_LPT_TABLE.keys().map(k => SHARD_LPT_TABLE.get(k).assign)
  pure val SHARD_ZERO_ITEMS_DOMAIN: Set[List[int]] =
    SHARD_LPT_TABLE.keys().map(k => SHARD_LPT_TABLE.get(k).zero)

  // quint verify --inductive-invariant mutateModelInductive で確かめる帰納的な不変条件。状態の各変数の取りうる値の範囲と、
  // mutateModelInvariant の論理積。どの手も直前の状態を見ずに結果を決めるので、mutateModelInvariant はそのまま帰納的になる。
  val mutateModelInductive = and {
    declared.in(DECLARED_LISTS),
    violated.in(VIOLATED_SETS),
    mbt_kind.in(MBT_KINDS),
    mbt_action.in(NAMES),
    mbt_item.in(NAMES),
    expect_action.in(ACTIONS),
    expect_item.in(setOf(ITEMS)),
    invariants_match.in(Set(true, false)),
    mbt_verdict.in(MBT_VERDICTS),
    rejected.in(Set(true, false)),
    control_item_rejected.in(Set(true, false)),
    control_parse_rejected.in(Set(true, false)),
    control_drop_rejected.in(Set(true, false)),
    replace_count.in(0.to(4)),
    replace_ok.in(Set(true, false)),
    replace_empty.in(Set(true, false)),
    mismatch_found.in(Set(true, false)),
    mismatch_action.in(NAMES),
    mismatch_item.in(NAMES),
    changes_event.in(EVENTS.union(Set(""))),
    changes_base_named.in(Set(true, false)),
    changes_base_is_commit.in(Set(true, false)),
    changes_required.in(Set(true, false)),
    changes_relevant.in(Set(true, false)),
    workflow_selected.in(Set(true, false)),
    workflow_required.in(Set(true, false)),
    changes_run.in(Set(true, false)),
    changes_reason.in(CHANGES_REASONS),
    shard_weights.in(SHARD_WEIGHT_SAMPLES),
    shard_requested.in(SHARD_REQUESTED_SAMPLES),
    shard_effective.in(0.to(4)),
    shard_assignments.in(SHARD_ASSIGNMENTS_DOMAIN),
    shard_zero_items.in(SHARD_ZERO_ITEMS_DOMAIN),
    shard_plan_result.in(SHARD_GATE_RESULTS),
    shard_gate_count.in(SHARD_GATE_COUNTS),
    shard_shards_result.in(SHARD_GATE_RESULTS),
    shard_gate_passes.in(Set(true, false)),
    mutateModelInvariant,
  }
}
