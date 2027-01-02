// 追跡しているパスを、それを持つパッケージにとっての役割に分ける判断（#285）の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/package_cohesion、
// MBT の driver は crates/fraktory-tool-decision/tests/package_cohesion_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/PackageCohesion.lean にある。
module package_cohesion {
  // root/dirs.../stem.ext のパス。dirs は、root とファイルの間のディレクトリ。
  type Path = { root: str, dirs: List[str], stem: str, ext: str }
  type Classified = { path: Path, role: str }
  // 欠けがあれば gap と gap_root に入り、roles は空になる。
  type Outcome = { gap: str, gap_root: str, roles: Set[Classified] }

  pure val ROOTS = ["crates", "tools", "xtask"]
  pure val ROLES = Set("Entry", "UnitTest", "Parent", "Leaf", "Outside")
  // _test で終わる名前。文字列の中身は Quint では見られないので、名前で決める。
  pure val TEST_STEMS = Set("node_test")
  pure val SRC_DIRS = Set(["src"], ["foo", "src"], ["group", "role", "src"], ["foo", "src", "node"],
    ["group", "role", "src", "node", "deep"])
  // src を名前に含むだけのディレクトリと、src がないもの。
  pure val OTHER_DIRS = Set([], ["foo"], ["foo", "tests"], ["foo", "src2"], ["foo", "my_src"], ["foo", "src_helper"])
  pure val STEMS = Set("lib", "main", "node", "node_test", "mod", "tests", "ignored_tests")

  pure def isRoot(root: str): bool = ROOTS.indices().exists(i => ROOTS[i] == root)
  pure def hasSrc(dirs: List[str]): bool = dirs.indices().exists(i => dirs[i] == "src")
  pure def isSource(path: Path): bool = isRoot(path.root) and path.ext == "rs" and hasSrc(path.dirs)
  pure def isEntry(path: Path): bool =
    (path.stem == "lib" or path.stem == "main") and path.dirs[path.dirs.length() - 1] == "src"

  // other が、path から拡張子を除いた名前のディレクトリの中（どの深さでも）にあるか。
  pure def isInside(other: Path, path: Path): bool = {
    val directory = path.dirs.append(path.stem)
    and {
      other.root == path.root,
      other.dirs.length() >= directory.length(),
      directory.indices().forall(i => i < other.dirs.length() and other.dirs[i] == directory[i]),
    }
  }

  pure def roleOf(path: Path, tracked: Set[Path]): str =
    if (not(isSource(path))) "Outside"
    else if (isEntry(path)) "Entry"
    else if (TEST_STEMS.contains(path.stem)) "UnitTest"
    else if (tracked.exists(other => isInside(other, path))) "Parent"
    else "Leaf"

  pure def gapUnder(root: str, tracked: Set[Path]): str =
    if (not(tracked.exists(p => p.root == root))) "MissingRoot"
    else if (not(tracked.exists(p => p.root == root and isSource(p)))) "NoRustSource"
    else ""

  pure val NO_ROLES: Set[Classified] = Set()

  pure def classify(tracked: Set[Path]): Outcome = {
    val gap_root = ROOTS.foldl("", (found, root) =>
      if (found != "" or gapUnder(root, tracked) == "") found else root)
    if (gap_root != "") { gap: gapUnder(gap_root, tracked), gap_root: gap_root, roles: NO_ROLES }
    else { gap: "", gap_root: "", roles: tracked.map(p => { path: p, role: roleOf(p, tracked) }) }
  }

  // ルートごとの土台。file は、そのルートに置くファイルの種類。
  pure def baseOf(root: str, file: str): Set[Path] =
    if (file == "source") Set({ root: root, dirs: ["base", "src"], stem: "lib", ext: "rs" })
    else if (file == "notRust") Set({ root: root, dirs: ["base", "src"], stem: "README", ext: "md" })
    else if (file == "notSrc") Set({ root: root, dirs: ["base", "tests"], stem: "base", ext: "rs" })
    else Set()

  pure val COMPLETE = ["source", "source", "source"]

  pure def baseline(files: List[str]): Set[Path] =
    Set(0, 1, 2).map(i => baseOf(ROOTS[i], files[i])).flatten()

  // path の隣に置くファイル。child、note、grandchild だけが、path と同じ名前のディレクトリに入る。
  pure def besideOf(path: Path, beside: str): Set[Path] =
    if (beside == "child") Set({ ...path, dirs: path.dirs.append(path.stem), stem: "child", ext: "rs" })
    else if (beside == "note") Set({ ...path, dirs: path.dirs.append(path.stem), stem: "README", ext: "md" })
    else if (beside == "grandchild")
      Set({ ...path, dirs: path.dirs.append(path.stem).append("deep"), stem: "child", ext: "rs" })
    else if (beside == "similar") Set({ ...path, dirs: path.dirs.append("nodebar"), stem: "child", ext: "rs" })
    else if (beside == "elsewhere")
      Set({ ...path, dirs: ["elsewhere", "src"].append(path.stem), stem: "child", ext: "rs" })
    else Set()

  var run_tracked: Set[Path]
  var outcome: Outcome

  action classifyWith(tracked: Set[Path]): bool = all {
    run_tracked' = tracked,
    outcome' = classify(tracked),
  }

  // 何も追跡していない。3つのルートがすべて欠けている。
  action init = classifyWith(Set())

  // 手は、src の下の .rs、対象外のパス、ルートの欠けの3つに入力を分ける。入力は重ならず、どの役割とどの欠けも
  // 乱数の再生でまれにならない。

  action classifySource = {
    nondet root = Set("crates", "tools", "xtask").oneOf()
    nondet dirs = SRC_DIRS.oneOf()
    nondet stem = STEMS.oneOf()
    nondet beside = Set("child", "note", "grandchild", "similar", "elsewhere", "nothing").oneOf()
    val path = { root: root, dirs: dirs, stem: stem, ext: "rs" }
    classifyWith(baseline(COMPLETE).union(Set(path)).union(besideOf(path, beside)))
  }

  // ルートの外、src の外、.rs でないもののどれか1つ以上に当たるパス。
  action classifyOutside = {
    nondet reason = Set("root", "src", "ext").oneOf()
    nondet root = Set("crates", "tools", "xtask").oneOf()
    nondet src_dirs = SRC_DIRS.oneOf()
    nondet other_dirs = OTHER_DIRS.oneOf()
    nondet stem = STEMS.oneOf()
    nondet ext = Set("md", "RS").oneOf()
    val path = {
      root: if (reason == "root") "docs" else root,
      dirs: if (reason == "src") other_dirs else src_dirs,
      stem: stem,
      ext: if (reason == "ext") ext else "rs",
    }
    classifyWith(baseline(COMPLETE).union(Set(path)))
  }

  action reportGap = {
    nondet crates_file = Set("source", "notRust", "notSrc", "missing").oneOf()
    nondet tools_file = Set("source", "notRust", "notSrc", "missing").oneOf()
    nondet xtask_file = (if (crates_file == "source" and tools_file == "source") Set("notRust", "notSrc", "missing")
      else Set("source", "notRust", "notSrc", "missing")).oneOf()
    classifyWith(baseline([crates_file, tools_file, xtask_file]))
  }

  action step = any { classifySource, classifyOutside, reportGap }

  // ---------- 不変条件 ----------

  // どのパスにも、ちょうど1つの役割が付く。
  val everyPathHasOneRole = outcome.roles != NO_ROLES implies and {
    outcome.roles.map(c => c.path) == run_tracked,
    outcome.roles.forall(c => ROLES.contains(c.role)),
    outcome.roles.forall(c => outcome.roles.forall(d => c.path == d.path implies c.role == d.role)),
  }

  // 対象外になるのは、3つのルートの src の下の .rs でないときだけ。src の深さは問わない。
  val outsideIffNotRustUnderSrc = outcome.roles.forall(c =>
    (c.role != "Outside") iff
      (Set("crates", "tools", "xtask").contains(c.path.root) and c.path.ext == "rs" and
        c.path.dirs.indices().exists(i => c.path.dirs[i] == "src")))

  // 入口は、src の直下の lib.rs と main.rs だけ。
  val entryIffDirectlyUnderSrc = outcome.roles.forall(c =>
    (c.role == "Entry") iff
      (c.role != "Outside" and Set("lib", "main").contains(c.path.stem) and
        c.path.dirs.indices().exists(i => i == c.path.dirs.length() - 1 and c.path.dirs[i] == "src")))

  // 単体テストは、_test.rs で終わるものだけ。
  val unitTestIffTestSuffix = outcome.roles.forall(c =>
    (c.role == "UnitTest") iff (c.role != "Outside" and c.path.stem == "node_test"))

  // 親は、入口でも単体テストでもなく、同じ名前のディレクトリに追跡しているパス（.rs でなくてもよい）があるものだけ。
  val parentIffSameNamedDirectory = outcome.roles.forall(c =>
    (c.role == "Parent") iff
      (not(Set("Outside", "Entry", "UnitTest").contains(c.role)) and
        run_tracked.exists(p => p.root == c.path.root and p.dirs.length() > c.path.dirs.length() and
          p.dirs.slice(0, c.path.dirs.length() + 1) == c.path.dirs.append(c.path.stem))))

  // mod.rs、tests.rs、*_tests.rs も、src の下にあれば末端か親になる。
  val testsAndModAreNotExcluded = outcome.roles.forall(c =>
    (c.role != "Outside" and Set("mod", "tests", "ignored_tests").contains(c.path.stem)) implies
      (c.role == "Leaf" or c.role == "Parent"))

  // src の上にディレクトリを足しても、役割は変わらない。
  pure def deeper(path: Path): Path = { ...path, dirs: ["added"].concat(path.dirs) }
  val depthDoesNotMatter = outcome.roles.forall(c =>
    roleOf(deeper(c.path), run_tracked.map(p => deeper(p))) == c.role)

  // パスがないか、src の下の .rs がないルートがあれば、役割を返さない。
  val gapIsNeverAnEmptyResult = (ROOTS.indices().exists(i =>
      not(run_tracked.exists(p => p.root == ROOTS[i] and isSource(p))))) implies
    (outcome.gap != "" and outcome.roles == NO_ROLES)

  // 名指したルートには、その欠けがある。
  val gapNamesTheFault = and {
    outcome.gap == "MissingRoot" implies not(run_tracked.exists(p => p.root == outcome.gap_root)),
    outcome.gap == "NoRustSource" implies and {
      run_tracked.exists(p => p.root == outcome.gap_root),
      not(run_tracked.exists(p => p.root == outcome.gap_root and isSource(p))),
    },
  }

  // 欠けがなければ、役割を返す。
  val completeRootsAreClassified = (ROOTS.indices().forall(i =>
      run_tracked.exists(p => p.root == ROOTS[i] and isSource(p)))) implies
    (outcome.gap == "" and outcome.roles != NO_ROLES)

  val packageCohesionInvariant = and {
    everyPathHasOneRole,
    outsideIffNotRustUnderSrc,
    entryIffDirectlyUnderSrc,
    unitTestIffTestSuffix,
    parentIffSameNamedDirectory,
    testsAndModAreNotExcluded,
    depthDoesNotMatter,
    gapIsNeverAnEmptyResult,
    gapNamesTheFault,
    completeRootsAreClassified,
  }
}
