// 末端を20件より多く直下に置くディレクトリを挙げる判断（#285）の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/package_cohesion/find_violations.rs、
// MBT の driver は crates/fraktory-tool-decision/tests/package_cohesion_limits_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/PackageCohesionLimits.lean にある。
//
// 役割は与えられたものとして扱い、分け方は models/tooling/package_cohesion.qnt に任せる。
module package_cohesion_limits {
  // dir の直下の、役割が role のファイルが count 件（1件以上）あること。件数で持つのは、ファイルの集合の要素を
  // 数えると Apalache の検査が遅いため。1件ずつの一致は、driver が本物のパスで確かめる。
  type Files = { dir: str, role: str, count: int }
  type Violation = { directory: str, members: Set[Files], count: int }

  pure val SRC = "crates/foo/src"
  pure val CHILD = "crates/foo/src/node"
  // ルートだけが違う、SRC と同じ名前のディレクトリ。
  pure val TWIN = "tools/foo/src"
  // 違反を挙げる順。どのルートの土台（BASELINE）にも末端はない。
  pure val DIRECTORIES = [SRC, CHILD, TWIN]
  pure val BASELINE = Set("crates/base/src", "tools/base/src", "xtask/src").map(dir =>
    { dir: dir, role: "Entry", count: 1 })

  pure def files(dir: str, role: str, count: int): Set[Files] =
    if (count > 0) Set({ dir: dir, role: role, count: count }) else Set()

  // SRC の直下に置く、末端でないファイル。parent は、中に README.md だけがある CHILD の親。
  pure def besideOf(beside: str): Set[Files] =
    if (beside == "entry") files(SRC, "Entry", 1)
    else if (beside == "test") files(SRC, "UnitTest", 1)
    else if (beside == "note") files(SRC, "Outside", 1)
    else if (beside == "parent") files(SRC, "Parent", 1).union(files(CHILD, "Outside", 1))
    else Set()

  pure def directLeaves(dir: str, tracked: Set[Files]): Set[Files] =
    tracked.filter(f => f.role == "Leaf" and f.dir == dir)

  pure def findViolations(tracked: Set[Files]): List[Violation] =
    DIRECTORIES.foldl([], (found, dir) => {
      val members = directLeaves(dir, tracked)
      val count = members.fold(0, (sum, f) => sum + f.count)
      if (count > 20) found.append({ directory: dir, members: members, count: count }) else found
    })

  var run_tracked: Set[Files]
  var violations: List[Violation]

  action countWith(added: Set[Files]): bool = all {
    run_tracked' = BASELINE.union(added),
    violations' = findViolations(BASELINE.union(added)),
  }

  action init = countWith(Set())

  // 手は、上限の前後を数える手と、子ディレクトリの末端を混ぜる手の2つに入力を分ける。2つ目は上限ちょうどの20件と
  // 21件を作らないので、上限の誤りは1つ目、数える範囲の誤りは2つ目だけに現れる。

  action countLeaves = {
    nondet leaves = Set(0, 19, 20, 21).oneOf()
    nondet beside = Set("nothing", "entry", "test", "note", "parent").oneOf()
    nondet twin_leaves = Set(0, 20, 21).oneOf()
    countWith(files(SRC, "Leaf", leaves).union(besideOf(beside)).union(files(TWIN, "Leaf", twin_leaves)))
  }

  // SRC には CHILD の親もある。
  action countBesideChild = {
    nondet leaves = Set(0, 19, 22).oneOf()
    nondet child_leaves = Set(2, 22).oneOf()
    countWith(files(SRC, "Leaf", leaves).union(files(SRC, "Parent", 1)).union(files(CHILD, "Leaf", child_leaves)))
  }

  action step = any { countLeaves, countBesideChild }

  // ---------- 不変条件 ----------

  // 違反の所属は、そのディレクトリの直下の末端の全部で、子ディレクトリの末端も末端でないものも入らない。
  // 件数は所属の数と一致する。
  val directLeavesExact = violations.indices().forall(i => {
    val leaves = { dir: violations[i].directory, role: "Leaf", count: violations[i].count }
    violations[i].members == Set(leaves) and run_tracked.contains(leaves)
  })

  // 違反になるのは、直下の末端が21件以上のディレクトリの全部で、どれも1回だけ現れる。
  val directoryLimitExact = and {
    run_tracked.forall(f => (f.role == "Leaf" and f.count >= 21) implies
      violations.indices().exists(i => violations[i].directory == f.dir)),
    violations.indices().forall(i =>
      run_tracked.exists(f => f.dir == violations[i].directory and f.role == "Leaf" and f.count >= 21)),
    violations.indices().forall(i => violations.indices().forall(j =>
      violations[i].directory == violations[j].directory implies i == j)),
  }

  val packageCohesionLimitsInvariant = and {
    directLeavesExact,
    directoryLimitExact,
  }
}
