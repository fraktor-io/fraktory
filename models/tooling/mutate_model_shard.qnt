// 変異検査の動的シャーディング（cargo xtask mutate-model-plan、mutate-model --shard、mutate-model-gate）の判断の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/mutate_model/shard、MBT の driver は
// crates/fraktory-tool-decision/tests/mutate_model_shard_mbt.rs、Lean の証明は
// verification/lean/FraktoryVerification/Tooling/MutateModel.lean にある。
//
// - 重み付き LPT による定義の分割と、シャードの中での元のソート順の列挙
// - 計画と全シャードの結果から、変異検査が飛ばされていないことを確かめる Anti-skip ゲート
//
// 変異の判定（models/tooling/mutate_model.qnt）とは状態も入力も共有しないので、独立したモデルに置く（docs/aeneas-guide.md）。
module mutate_model_shard {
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
      keepShard,
    }
  }

  action step = any { decideShard, decideShardGate }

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

  // どの手も直前の状態を読まず、不変条件はそれぞれ片方の手が書く変数だけを見る。
  val mutateModelShardInvariant = and {
    shardPartitionAndOrderValid,
    shardGateAntiSkip,
  }
}
