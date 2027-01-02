// 末端を20件より多く直下に置くディレクトリと、その中の5件より多いファイルが共有する接頭辞を挙げる判断（#285）の
// 参照モデル。判断の Rust は crates/fraktory-tool-decision/src/package_cohesion の find_violations.rs と prefix.rs、
// MBT の driver は crates/fraktory-tool-decision/tests/package_cohesion_limits_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/PackageCohesionLimits.lean にある。
//
// 役割は与えられたものとして扱い、分け方は models/tooling/package_cohesion.qnt に任せる。
module package_cohesion_limits {
  // dir の直下の、役割が role で、`.rs` を除いた名前が name のファイルが count 件（1件以上）あること。件数で持つのは、
  // ファイルの集合の要素を数えると Apalache の検査が遅いため。1件ずつの一致は、driver が本物のパスで確かめる。
  // name の `foo_*` は foo_a、foo_b、… で、`*` の中に `_` は無い。PLAIN は、どの接頭辞にも入らない名前。
  type Files = { dir: str, role: str, name: str, count: int }
  // prefix は、直下の末端の上限の違反では NO_PREFIX。
  type Violation = { directory: str, prefix: str, members: Set[Files], count: int }

  pure val SRC = "crates/foo/src"
  pure val CHILD = "crates/foo/src/node"
  // ルートだけが違う、SRC と同じ名前のディレクトリ。
  pure val TWIN = "tools/foo/src"
  // 違反を挙げる順。どのルートの土台（BASELINE）にも末端はない。
  pure val DIRECTORIES = [SRC, CHILD, TWIN]
  pure val BASELINE = Set("crates/base/src", "tools/base/src", "xtask/src").map(dir =>
    { dir: dir, role: "Entry", name: "lib", count: 1 })
  pure val PLAIN = "(plain)"
  pure val NO_PREFIX = "(none)"
  // 接頭辞の違反を挙げる順。標本の名前から作れる組の全部。
  pure val GROUPS = [
    { dir: SRC, prefix: "foo" }, { dir: SRC, prefix: "foo_bar" }, { dir: SRC, prefix: "lib" },
    { dir: SRC, prefix: "x" }, { dir: SRC, prefix: "x_test" }, { dir: TWIN, prefix: "foo" },
  ]
  // 名前を、左右が空でない `_` のどれかで分けたときの左側。
  pure val SPLITS = Set(("foo", "foo_*"), ("foo", "foo_bar"), ("foo", "foo_bar_*"), ("foo_bar", "foo_bar_*"),
    ("lib", "lib_*"), ("x", "x_test"), ("x", "x_test_*"), ("x_test", "x_test_*"))
  // foo の組に混ぜる、dir の直下の name と、SRC の直下の末端 tails の count 件。似た名前、入口、単体テスト、
  // 二重の接頭辞（foo_bar は foo では分けた末端、foo_bar では頭）、別のディレクトリの同じ名前の順に並べる。
  pure val NAMESAKES = Set(
    { dir: SRC, role: "Leaf", name: "foobar", tails: PLAIN, count: 0 },
    { dir: SRC, role: "Entry", name: "lib", tails: "lib_*", count: 5 },
    { dir: SRC, role: "UnitTest", name: "x_test", tails: "x_test_*", count: 5 },
    { dir: SRC, role: "Leaf", name: "foo_bar", tails: "foo_bar_*", count: 4 },
    { dir: SRC, role: "Leaf", name: "foo_bar", tails: "foo_bar_*", count: 5 },
    { dir: TWIN, role: "Leaf", name: "foo", tails: PLAIN, count: 0 })

  pure def named(dir: str, role: str, name: str, count: int): Set[Files] =
    if (count > 0) Set({ dir: dir, role: role, name: name, count: count }) else Set()

  pure def files(dir: str, role: str, count: int): Set[Files] = named(dir, role, PLAIN, count)

  // SRC の直下に置く、末端でないファイル。parent は、中に README.md だけがある CHILD の親。
  pure def besideOf(beside: str): Set[Files] =
    if (beside == "entry") named(SRC, "Entry", "lib", 1)
    else if (beside == "test") named(SRC, "UnitTest", "x_test", 1)
    else if (beside == "note") files(SRC, "Outside", 1)
    else if (beside == "parent") files(SRC, "Parent", 1).union(files(CHILD, "Outside", 1))
    else Set()

  pure def directLeaves(dir: str, tracked: Set[Files]): Set[Files] =
    tracked.filter(f => f.role == "Leaf" and f.dir == dir)

  // `_` で分けた末端。
  pure def prefixTails(dir: str, prefix: str, tracked: Set[Files]): Set[Files] =
    tracked.filter(f => f.dir == dir and f.role == "Leaf" and SPLITS.contains((prefix, f.name)))

  // 接頭辞そのものが名前の、末端か親。
  pure def prefixHeads(dir: str, prefix: str, tracked: Set[Files]): Set[Files] =
    tracked.filter(f => f.dir == dir and Set("Leaf", "Parent").contains(f.role) and f.name == prefix)

  pure def sizeOf(members: Set[Files]): int = members.fold(0, (sum, f) => sum + f.count)

  pure def overDirectories(tracked: Set[Files]): List[Violation] =
    DIRECTORIES.foldl([], (found, dir) => {
      val members = directLeaves(dir, tracked)
      val count = sizeOf(members)
      if (count > 20) found.append({ directory: dir, prefix: NO_PREFIX, members: members, count: count }) else found
    })

  // ディレクトリの違反の後に、接頭辞の違反を続ける。
  pure def findViolations(tracked: Set[Files]): List[Violation] =
    GROUPS.foldl(overDirectories(tracked), (found, group) => {
      val tails = prefixTails(group.dir, group.prefix, tracked)
      val heads = prefixHeads(group.dir, group.prefix, tracked)
      val count = sizeOf(tails) + sizeOf(heads)
      if (count > 5)
        found.append({ directory: group.dir, prefix: group.prefix, members: tails.union(heads), count: count })
      else found
    })

  var run_tracked: Set[Files]
  var violations: List[Violation]

  action countWith(added: Set[Files]): bool = all {
    run_tracked' = BASELINE.union(added),
    violations' = findViolations(BASELINE.union(added)),
  }

  action init = countWith(Set())

  // 手は、直下の上限の前後を数える手、子ディレクトリの末端を混ぜる手、接頭辞の上限の前後を数える手の3つに入力を
  // 分ける。直下の末端が20件か21件になるのは1つ目だけ、CHILD の末端があるのは2つ目だけ、接頭辞を共有するのは3つ目
  // だけなので、誤りごとに現れる手が1つに決まる。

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

  action countPrefix = {
    nondet tails = Set(0, 4, 5, 6).oneOf()
    nondet head_role = Set("nothing", "Leaf", "Parent").oneOf()
    nondet other = NAMESAKES.oneOf()
    nondet plain = Set(0, 22).oneOf()
    countWith(named(SRC, "Leaf", "foo_*", tails)
      .union(named(SRC, head_role, "foo", if (head_role == "nothing") 0 else 1))
      .union(files("crates/foo/src/foo", "Outside", if (head_role == "Parent") 1 else 0))
      .union(named(other.dir, other.role, other.name, 1))
      .union(named(SRC, "Leaf", other.tails, other.count))
      .union(files(SRC, "Leaf", plain)))
  }

  action step = any { countLeaves, countBesideChild, countPrefix }

  // ---------- 不変条件 ----------

  pure def belongs(f: Files, dir: str, prefix: str): bool = f.dir == dir and or {
    f.role == "Leaf" and (f.name == prefix or SPLITS.contains((prefix, f.name))),
    f.role == "Parent" and f.name == prefix,
  }

  def reportedExactlyWhen(dir: str, prefix: str, over: bool): bool =
    violations.foldl(0, (n, v) => if (v.directory == dir and v.prefix == prefix) n + 1 else n) == (if (over) 1 else 0)

  // 違反の所属は、そのディレクトリの直下の末端の全部で、子ディレクトリの末端も末端でないものも入らない。
  // 件数は所属の数と一致する。
  val directLeavesExact = violations.indices().forall(i => violations[i].prefix == NO_PREFIX implies and {
    violations[i].members == run_tracked.filter(f => f.role == "Leaf" and f.dir == violations[i].directory),
    violations[i].count == sizeOf(violations[i].members),
  })

  // 違反になるのは、直下の末端が21件以上のディレクトリの全部で、どれも1回だけ現れる。
  val directoryLimitExact = DIRECTORIES.indices().forall(d => reportedExactlyWhen(DIRECTORIES[d], NO_PREFIX,
    sizeOf(run_tracked.filter(f => f.role == "Leaf" and f.dir == DIRECTORIES[d])) >= 21))

  // 接頭辞の違反の所属は、そのディレクトリの直下の、接頭辞と `_` の後に続きがある末端の全部と、接頭辞そのものが名前の
  // 末端か親。入口、単体テスト、似た名前、別のディレクトリのファイルは入らない。件数は所属の数と一致し、末端の頭を
  // 2度数えない。
  val prefixMembersExact = violations.indices().forall(i => violations[i].prefix != NO_PREFIX implies and {
    violations[i].members == run_tracked.filter(f => belongs(f, violations[i].directory, violations[i].prefix)),
    violations[i].count == sizeOf(violations[i].members),
  })

  // 接頭辞の違反になるのは、その接頭辞を共有するファイルが6件以上のときだけで、どれも1回だけ現れる。
  val prefixLimitExact = GROUPS.indices().forall(g => reportedExactlyWhen(GROUPS[g].dir, GROUPS[g].prefix,
    sizeOf(run_tracked.filter(f => belongs(f, GROUPS[g].dir, GROUPS[g].prefix))) >= 6))

  val packageCohesionLimitsInvariant = and {
    directLeavesExact,
    directoryLimitExact,
    prefixMembersExact,
    prefixLimitExact,
  }
}
