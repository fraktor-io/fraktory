//! Example and property tests for `fraktory_tool_decision::package_cohesion`.

use std::collections::{BTreeMap, BTreeSet};

use fraktory_tool_decision::package_cohesion::{
  classify, find_violations, CohesionViolation, InventoryGap, Role, SourceRoot, TrackedPath,
};
use proptest::{collection::vec, prelude::*, sample::select};

/// One Rust source per root, so that the other paths of a test decide the result.
const BASELINE: [&str; 3] = ["crates/base/src/lib.rs", "tools/base/src/lib.rs", "xtask/src/main.rs"];

const ROOTS: [(SourceRoot, &str); 3] =
  [(SourceRoot::Crates, "crates"), (SourceRoot::Tools, "tools"), (SourceRoot::Xtask, "xtask")];

fn tracked<S: AsRef<str>>(paths: &[S]) -> Vec<TrackedPath> {
  paths.iter().map(|path| TrackedPath::new(path.as_ref().as_bytes().to_vec())).collect()
}

/// The roles of `paths`, in order, in a repository that also tracks [`BASELINE`].
fn roles<S: AsRef<str>>(paths: &[S]) -> Vec<Role> {
  let mut all: Vec<_> = paths.iter().map(AsRef::as_ref).collect();
  all.extend(BASELINE);
  let mut roles = classify(&tracked(&all)).expect("every root has a source");
  assert_eq!(roles.len(), all.len());
  roles.truncate(paths.len());
  roles
}

fn role(path: &str) -> Role {
  roles(&[path])[0]
}

#[test]
fn packages_follow_the_same_rule_at_both_depths() {
  for package in ["crates/attractor", "crates/attractor/domain", "tools/req-trace", "xtask"] {
    let paths = ["lib.rs", "main.rs", "node.rs", "node/child.rs", "node_test.rs", "node/child_test.rs", "edge.rs"]
      .map(|name| format!("{package}/src/{name}"));
    assert_eq!(
      roles(&paths),
      [Role::Entry, Role::Entry, Role::Parent, Role::Leaf, Role::UnitTest, Role::UnitTest, Role::Leaf],
      "{package}"
    );
  }
}

#[test]
fn only_files_directly_in_src_are_entries() {
  for path in ["crates/foo/src/bin/main.rs", "crates/foo/src/node/lib.rs", "crates/foo/src/mylib.rs"] {
    assert_eq!(role(path), Role::Leaf, "{path}");
  }
  assert_eq!(roles(&["crates/foo/src/lib.rs", "crates/foo/src/lib/a.rs"]), [Role::Entry, Role::Leaf]);
  assert_eq!(roles(&["crates/foo/src/a/src/lib.rs", "crates/foo/src/a/lib.rs"]), [Role::Entry, Role::Leaf]);
}

#[test]
fn unit_tests_need_the_test_suffix() {
  assert_eq!(roles(&["crates/a/src/b_test.rs", "crates/a/src/b_test/c.rs"]), [Role::UnitTest, Role::Leaf]);
  for name in ["test.rs", "latest.rs", "mod.rs", "tests.rs", "ignored_tests.rs", "b_test_case.rs"] {
    assert_eq!(role(&format!("crates/a/src/{name}")), Role::Leaf, "{name}");
  }
}

#[test]
fn mod_and_tests_files_are_ordinary_sources() {
  for stem in ["mod", "tests", "ignored_tests"] {
    let paths = [format!("xtask/src/{stem}.rs"), format!("xtask/src/{stem}/a.rs")];
    assert_eq!(roles(&paths[..1]), [Role::Leaf], "{stem}");
    assert_eq!(roles(&paths), [Role::Parent, Role::Leaf], "{stem}");
  }
}

#[test]
fn a_parent_needs_a_tracked_path_in_the_directory_of_its_name() {
  let foo = "crates/a/src/foo.rs";
  for inside in ["foo/a.rs", "foo/deep/a.rs", "foo/README.md", "foo/a_test.rs"] {
    assert_eq!(roles(&[foo, &format!("crates/a/src/{inside}")])[0], Role::Parent, "{inside}");
  }
  for other in ["foobar/a.rs", "fo/a.rs", "foo_bar.rs", "foo.rs.orig", "foo", "b/foo/a.rs", "foo.rs/a.rs"] {
    assert_eq!(roles(&[foo, &format!("crates/a/src/{other}")])[0], Role::Leaf, "{other}");
  }
  assert_eq!(roles(&[foo, "crates/b/src/foo/a.rs", "tools/a/src/foo/a.rs"])[0], Role::Leaf);
}

#[test]
fn other_paths_are_outside() {
  for path in [
    "crates/a/tests/b.rs",
    "crates/a/examples/b.rs",
    "crates/a/benches/b.rs",
    "crates/a/build.rs",
    "crates/a/src2/b.rs",
    "crates/a/my_src/b.rs",
    "crates/a/src_helper/b.rs",
    "crates/a/src.rs",
    "crates/a/src/README.md",
    "crates/a/src/b.RS",
    "crates/a/src/b.rs.orig",
    "crates/a/src/brs",
    "crates/a/Src/b.rs",
    "src/b.rs",
    "docs/a/src/b.rs",
    "crates2/a/src/b.rs",
    "vendor/crates/a/src/b.rs",
    "crates",
    "",
  ] {
    assert_eq!(role(path), Role::Outside, "{path}");
  }
}

#[test]
fn a_root_without_sources_is_an_error() {
  for (root, name) in ROOTS {
    let others: Vec<_> = BASELINE.into_iter().filter(|path| !path.starts_with(name)).collect();
    assert_eq!(classify(&tracked(&others)), Err(InventoryGap::MissingRoot(root)));
    for path in ["Cargo.toml", "a/src/README.md", "a/tests/b.rs", "a/src2/b.rs"] {
      let path = format!("{name}/{path}");
      let paths = [others.as_slice(), &[&path]].concat();
      assert_eq!(classify(&tracked(&paths)), Err(InventoryGap::NoRustSource(root)), "{path}");
    }
    // 単体テストだけでも、.rs はある。
    let test = format!("{name}/a/src/b_test.rs");
    assert!(classify(&tracked(&[others.as_slice(), &[&test]].concat())).is_ok());
  }
  assert_eq!(classify(&[]), Err(InventoryGap::MissingRoot(SourceRoot::Crates)));
  assert_eq!(classify(&tracked(&["crates/a", "xtask/b"])), Err(InventoryGap::NoRustSource(SourceRoot::Crates)));
}

/// The paths of `count` leaves directly in `directory`.
fn leaves(directory: &str, count: usize) -> Vec<String> {
  (0..count).map(|i| format!("{directory}/leaf{i}.rs")).collect()
}

/// One character per byte, so that different bytes stay different.
fn text(bytes: &[u8]) -> String {
  bytes.iter().copied().map(char::from).collect()
}

/// A directory with its leaves, or with one of its prefixes and the files that share it.
type Place = (String, Option<String>);

/// The violations of `paths` in a repository that also tracks [`BASELINE`], each with its members in order.
fn violations<S: AsRef<[u8]>>(paths: &[S]) -> Vec<(Place, Vec<String>)> {
  let mut all: Vec<_> = paths.iter().map(|path| TrackedPath::new(path.as_ref().to_vec())).collect();
  all.extend(tracked(&BASELINE));
  let named = |violation: &CohesionViolation| {
    assert_eq!(violation.count(), violation.members().len());
    let place = (text(violation.directory()), violation.prefix().map(text));
    (place, violation.members().iter().map(|path| text(path.as_bytes())).collect())
  };
  find_violations(&all).expect("every root has a source").iter().map(named).collect()
}

/// The violation of the leaves directly in `directory`.
fn direct(directory: &str, members: &[String]) -> (Place, Vec<String>) {
  ((directory.to_owned(), None), members.to_vec())
}

#[test]
fn a_directory_holds_up_to_twenty_leaves() {
  for directory in ["crates/a/src", "crates/a/b/src/node", "tools/a/src", "xtask/src"] {
    for count in [0, 1, 19, 20] {
      assert_eq!(violations(&leaves(directory, count)), [], "{directory} {count}");
    }
    for count in [21, 22] {
      let leaves = leaves(directory, count);
      assert_eq!(violations(&leaves), [direct(directory, &leaves)], "{directory} {count}");
    }
  }
}

#[test]
fn leaves_of_other_directories_do_not_count() {
  for other in ["crates/a/src/node/b.rs", "crates/a/src/b/c/d.rs", "crates/a/src2/src/b.rs", "tools/a/src/b.rs"] {
    assert_eq!(violations(&[leaves("crates/a/src", 20), vec![other.to_owned()]].concat()), [], "{other}");
  }
}

#[test]
fn each_directory_over_the_limit_is_reported_once() {
  for other in ["crates/b/src", "crates/a/src/node", "crates/a/srcs/src", "tools/a/src"] {
    let (first, second) = (leaves("crates/a/src", 21), leaves(other, 21));
    let expected = [direct("crates/a/src", &first), direct(other, &second)];
    assert_eq!(violations(&[first.as_slice(), &second].concat()), expected, "{other}");
    // 2つのディレクトリのパスが交互に並んでも、違反は分かれない。
    let mixed: Vec<_> = first.iter().zip(&second).flat_map(|(a, b)| [a, b]).collect();
    assert_eq!(violations(&mixed), expected, "{other}");
  }
}

#[test]
fn only_leaves_count() {
  let twenty = leaves("crates/a/src", 20);
  for other in ["lib.rs", "main.rs", "leaf_test.rs", "README.md"] {
    assert_eq!(violations(&[twenty.as_slice(), &[format!("crates/a/src/{other}")]].concat()), [], "{other}");
  }
  for stem in ["mod", "tests", "ignored_tests"] {
    let paths = [twenty.as_slice(), &[format!("crates/a/src/{stem}.rs")]].concat();
    assert_eq!(violations(&paths), [direct("crates/a/src", &paths)], "{stem}");
  }
}

#[test]
fn a_parent_is_not_a_leaf_of_its_directory() {
  let mut paths = leaves("crates/a/src", 21);
  paths.push("crates/a/src/foo.rs".to_owned());
  assert_eq!(violations(&paths), [direct("crates/a/src", &paths)]);
  paths.push("crates/a/src/foo/README.md".to_owned());
  assert_eq!(violations(&paths), [direct("crates/a/src", &paths[..21])]);
  paths.push("crates/a/src/leaf0/README.md".to_owned());
  assert_eq!(violations(&paths), []);
}

#[test]
fn a_repeated_path_counts_again() {
  let paths = [leaves("crates/a/src", 20), leaves("crates/a/src", 1)].concat();
  assert_eq!(violations(&paths), [direct("crates/a/src", &paths)]);
}

/// The paths of the `names` directly in `crates/a/src`.
fn sources(names: &[&str]) -> Vec<String> {
  names.iter().map(|name| format!("crates/a/src/{name}.rs")).collect()
}

/// Seven leaves that share the prefix `foo`.
const TAILS: [&str; 7] = ["foo_a", "foo_b", "foo_c", "foo_d", "foo_e", "foo_f", "foo_g"];

/// The violation of `prefix` in `directory`.
fn shared_in(directory: &str, prefix: &str, members: &[String]) -> (Place, Vec<String>) {
  ((directory.to_owned(), Some(prefix.to_owned())), members.to_vec())
}

/// The violation of `prefix` in `crates/a/src`.
fn shared(prefix: &str, members: &[String]) -> (Place, Vec<String>) {
  shared_in("crates/a/src", prefix, members)
}

#[test]
fn a_prefix_is_shared_by_up_to_five_files() {
  for count in [1, 4, 5] {
    assert_eq!(violations(&sources(&TAILS[..count])), [], "{count}");
  }
  for count in [6, 7] {
    let paths = sources(&TAILS[..count]);
    assert_eq!(violations(&paths), [shared("foo", &paths)], "{count}");
  }
}

#[test]
fn packages_at_both_depths_share_prefixes() {
  for directory in ["crates/a/src", "crates/a/b/src", "crates/a/b/src/node", "tools/a/src", "xtask/src"] {
    let paths = ["a_a", "a_b", "a_c", "a_d", "a_e", "a_f"].map(|name| format!("{directory}/{name}.rs"));
    assert_eq!(violations(&paths[..5]), [], "{directory}");
    assert_eq!(violations(&paths), [shared_in(directory, "a", &paths)], "{directory}");
  }
}

#[test]
fn the_parent_of_the_prefix_counts_for_the_prefix_only() {
  let paths = [sources(&TAILS[..5]), sources(&["foo", "foo/README"])].concat();
  let paths: Vec<_> = paths.iter().map(|path| path.replace("README.rs", "README.md")).collect();
  assert_eq!(roles(&paths)[4..], [Role::Leaf, Role::Parent, Role::Outside]);
  assert_eq!(violations(&paths), [shared("foo", &paths[..6])]);
  assert_eq!(violations(&paths[1..]), []);
  // 直下の末端は、接頭辞の5件と、ほかの15件で20件。親は足されない。
  let twenty = [paths, leaves("crates/a/src", 15)].concat();
  assert_eq!(violations(&twenty), [shared("foo", &twenty[..6])]);
}

#[test]
fn a_leaf_named_like_the_prefix_counts_once() {
  for head in 0..5 {
    let mut names = TAILS[..5].to_vec();
    names.insert(head, "foo");
    assert_eq!(violations(&sources(&names)), [shared("foo", &sources(&names))], "{head}");
    names.pop();
    assert_eq!(violations(&sources(&names)), [], "{head}");
  }
}

#[test]
fn a_name_counts_for_each_of_its_prefixes() {
  let inner = ["foo_bar_baz", "foo_bar_a", "foo_bar_b", "foo_bar_c", "foo_bar_d"];
  let five = sources(&inner);
  assert_eq!(violations(&five), []);
  let with_head = [five.as_slice(), &sources(&["foo_bar"])].concat();
  assert_eq!(violations(&with_head), [shared("foo", &with_head), shared("foo_bar", &with_head)]);
  let with_tail = [five.as_slice(), &sources(&["foo_a"])].concat();
  assert_eq!(violations(&with_tail), [shared("foo", &with_tail)]);
  let with_both = [with_head.as_slice(), &sources(&["foo"])].concat();
  assert_eq!(violations(&with_both), [shared("foo", &with_both), shared("foo_bar", &with_head)]);
}

#[test]
fn other_names_and_directories_do_not_share_the_prefix() {
  let five = sources(&TAILS[..5]);
  for other in [
    "a/src/foobar",
    "a/src/fo",
    "a/src/foo_",
    "a/src/_foo",
    "a/src/foo/foo_f",
    "a/src/foo_f/a",
    "b/src/foo",
    "b/src/foo_f",
  ] {
    assert_eq!(violations(&[five.as_slice(), &[format!("crates/{other}.rs")]].concat()), [], "{other}");
  }
  // 続きの無い頭だけでは、同じ名前がいくつあっても組にならない。
  assert_eq!(violations(&["crates/a/src/foo.rs"; 6]), []);
  assert_eq!(violations(&[["crates/a/src/foo.rs"; 6].as_slice(), &["crates/a/src/foo/a.rs"]].concat()), []);
}

#[test]
fn an_underscore_needs_something_on_both_sides() {
  for edge in [["_a", "_b", "_c", "_d", "_e", "_f"], ["a_", "b_", "c_", "d_", "e_", "f_"]] {
    assert_eq!(violations(&sources(&edge)), []);
  }
  let doubled = sources(&["a__a", "a__b", "a__c", "a__d", "a__e", "a__f"]);
  assert_eq!(violations(&doubled), [shared("a", &doubled), shared("a_", &doubled)]);
  // `a_.rs` は `a_` の頭で、`a` の続きが空なので `a` には入らない。
  let with_head = [&doubled[..5], &sources(&["a_"])].concat();
  assert_eq!(violations(&with_head), [shared("a_", &with_head)]);
  let leading = sources(&["_a_a", "_a_b", "_a_c", "_a_d", "_a_e", "_a"]);
  assert_eq!(violations(&leading), [shared("_a", &leading)]);
}

#[test]
fn entries_and_unit_tests_do_not_share_a_prefix() {
  for name in ["lib", "main", "x_test"] {
    let mut paths: Vec<_> = TAILS[..5].iter().map(|tail| tail.replace("foo", name)).collect();
    paths.push(name.to_owned());
    let paths = sources(&paths.iter().map(String::as_str).collect::<Vec<_>>());
    assert_eq!(violations(&paths), [], "{name}");
  }
  assert_eq!(violations(&[sources(&TAILS[..5]), sources(&["foo_f_test"])].concat()), []);
}

#[test]
fn a_directory_and_its_prefixes_are_reported_together() {
  let paths = [sources(&TAILS[..6]), leaves("crates/a/src", 15)].concat();
  assert_eq!(violations(&paths), [direct("crates/a/src", &paths), shared("foo", &paths[..6])]);
  let other: Vec<_> = paths[..6].iter().map(|path| path.replace("crates/a", "tools/b")).collect();
  let mixed: Vec<_> = other.iter().zip(&paths).flat_map(|(a, b)| [a.clone(), b.clone()]).collect();
  assert_eq!(violations(&mixed), [shared_in("tools/b/src", "foo", &other), shared("foo", &paths[..6])]);
}

#[test]
fn a_directory_named_like_a_prefix_is_told_apart_from_it() {
  let six: Vec<_> = ('a'..='f').map(|name| format!("xtask/src/foo_{name}.rs")).collect();
  let many: Vec<_> = ('a'..='u').map(|name| format!("xtask/src/foo_*/{name}.rs")).collect();
  let paths = [six.as_slice(), &many].concat();
  let (many, six) = (direct("xtask/src/foo_*", &many), shared_in("xtask/src", "foo", &six));
  assert_eq!(violations(&paths), [many.clone(), six.clone()]);
  assert_eq!(over_the_limits(&paths), [six, many]);
}

#[test]
fn a_gap_comes_before_the_violations() {
  let over = [leaves("crates/a/src", 21), sources(&TAILS)].concat();
  assert_eq!(find_violations(&tracked(&over)), Err(InventoryGap::MissingRoot(SourceRoot::Tools)));
  let paths = [over, vec!["tools/README.md".to_owned(), "xtask/src/main.rs".to_owned()]].concat();
  assert_eq!(find_violations(&tracked(&paths)), Err(InventoryGap::NoRustSource(SourceRoot::Tools)));
}

/// The rule of each role, stated on the segments of the path instead of its bytes.
fn admitted(path: &str, all: &[String]) -> Vec<Role> {
  let segments: Vec<_> = path.split('/').collect();
  let (name, dirs) = segments.split_last().expect("split never returns nothing");
  let source =
    dirs.first().is_some_and(|root| ["crates", "tools", "xtask"].contains(root)) && dirs[1..].contains(&"src");
  let stem = name.strip_suffix(".rs").filter(|_| source);
  let entry = dirs.last() == Some(&"src") && ["lib.rs", "main.rs"].contains(name);
  let test = name.ends_with("_test.rs");
  let parent = stem.is_some_and(|stem| {
    let directory = [dirs, &[stem]].concat();
    all.iter().any(|other| {
      let other: Vec<_> = other.split('/').collect();
      other.len() > directory.len() && other.starts_with(&directory)
    })
  });
  let rules = [
    (Role::Entry, stem.is_some() && entry),
    (Role::UnitTest, stem.is_some() && test && !entry),
    (Role::Parent, stem.is_some() && parent && !entry && !test),
    (Role::Leaf, stem.is_some() && !parent && !entry && !test),
    (Role::Outside, stem.is_none()),
  ];
  rules.into_iter().filter(|(_, admits)| *admits).map(|(role, _)| role).collect()
}

/// Paths from a few segments, so that similar names and directories of the same name come up often.
fn path() -> impl Strategy<Value = String> {
  let root = select(vec!["crates", "tools", "xtask", "docs", "src"]);
  let dir = select(vec!["src", "src", "src2", "my_src", "foo", "foobar", "foo_test", "lib", "mod", "tests"]);
  let stem = select(vec!["lib", "main", "foo", "foobar", "foo_test", "mod", "tests", "ignored_tests", "src"]);
  let extension = select(vec![".rs", ".rs", ".rs", ".md", ".RS", ""]);
  (root, vec(dir, 0..5), stem, extension).prop_map(|(root, dirs, stem, extension)| {
    [&[root], dirs.as_slice(), &[&format!("{stem}{extension}")]].concat().join("/")
  })
}

/// The directories and the prefixes over their limits in the order of their names, each with its members in the order of
/// `paths`. They are counted from the roles of [`admitted`] instead of `classify` and from the parts of the names instead
/// of their bytes. A repeated path counts again.
fn over_the_limits(paths: &[String]) -> Vec<(Place, Vec<String>)> {
  let all: Vec<_> = paths.iter().cloned().chain(BASELINE.map(str::to_owned)).collect();
  let mut places = BTreeMap::<Place, BTreeSet<_>>::new();
  let mut heads = Vec::new();
  for (at, path) in all.iter().enumerate() {
    let role = admitted(path, &all);
    if role != [Role::Leaf] && role != [Role::Parent] {
      continue;
    }
    let (directory, file) = path.rsplit_once('/').expect("a source lies in a src directory");
    let stem = file.strip_suffix(".rs").expect("a source is a .rs file");
    heads.push(((directory.to_owned(), Some(stem.to_owned())), at));
    if role == [Role::Leaf] {
      places.entry((directory.to_owned(), None)).or_default().insert(at);
      let parts: Vec<_> = stem.split('_').collect();
      for (left, right) in (1..parts.len()).map(|cut| (parts[..cut].join("_"), parts[cut..].join("_"))) {
        if !left.is_empty() && !right.is_empty() {
          places.entry((directory.to_owned(), Some(left))).or_default().insert(at);
        }
      }
    }
  }
  for (head, at) in heads {
    places.entry(head).and_modify(|members| _ = members.insert(at));
  }
  places.retain(|(_, prefix), members| members.len() > if prefix.is_some() { 5 } else { 20 });
  let named = |members: BTreeSet<usize>| members.into_iter().map(|at| all[at].clone()).collect();
  places.into_iter().map(|(place, members)| (place, named(members))).collect()
}

/// Any bytes, and any bytes as a part of a name beside others, so that both limits are crossed.
fn bytes() -> impl Strategy<Value = Vec<u8>> {
  let directory = select(vec!["xtask/src/", "crates/a/b/src/"]);
  let near = (directory, select(vec!["", "foo", "foo_", "foo_bar_"]), vec(any::<u8>(), 0..4))
    .prop_map(|(directory, stem, tail)| [directory.as_bytes(), stem.as_bytes(), &tail, b".rs"].concat());
  prop_oneof![1 => vec(any::<u8>(), 0..40), 2 => near]
}

/// Each path once, in any order: a few directories around the limit, names around the limit of a prefix, and other paths
/// that can turn leaves into parents.
fn crowded() -> impl Strategy<Value = Vec<String>> {
  let directory =
    select(vec!["crates/a/src", "crates/a/src/foo", "crates/b/src", "tools/a/src", "xtask/src", "docs/src"]);
  let counts = vec((directory, 18_usize..24), 1..4);
  let note = (select(vec!["crates/a/src", "xtask/src"]), 0_usize..24)
    .prop_map(|(directory, i)| format!("{directory}/leaf{i}/README.md"));
  let stem = select(vec!["foo", "foo_bar", "foo_", "_foo", "foobar", "x_test", "lib", "main"]);
  let tail = select(vec!["", "", "_", "_a", "_b", "_c", "_d", "_e", "__a", "_bar", "_bar_a", "_test"]);
  let end = select(vec![".rs", ".rs", ".rs", ".rs", ".rs", "/README.md"]);
  let similar = (select(vec!["crates/a/src", "crates/a/src", "tools/a/src"]), stem, tail, end)
    .prop_map(|(directory, stem, tail, end)| format!("{directory}/{stem}{tail}{end}"));
  (counts, vec(note, 0..3), vec(prop_oneof![1 => path(), 4 => similar], 0..40))
    .prop_map(|(counts, notes, others)| {
      let leaves = counts.into_iter().flat_map(|(directory, count)| leaves(directory, count));
      let paths: BTreeSet<_> = leaves.chain(notes).chain(others).filter(|path| !BASELINE.contains(&&**path)).collect();
      paths.into_iter().collect::<Vec<_>>()
    })
    .prop_shuffle()
}

proptest! {
  #[test]
  fn violations_are_the_directories_and_prefixes_over_their_limits_in_any_order(paths in crowded()) {
    let mut found = violations(&paths);
    found.sort();
    prop_assert_eq!(found, over_the_limits(&paths));
  }

  #[test]
  fn every_path_gets_the_one_role_whose_rule_admits_it(paths in vec(path(), 1..12)) {
    let all: Vec<_> = paths.iter().cloned().chain(BASELINE.map(str::to_owned)).collect();
    for (path, role) in paths.iter().zip(roles(&paths)) {
      prop_assert_eq!(admitted(path, &all), [role], "{} in {:?}", path, all);
    }
  }

  #[test]
  fn directories_above_src_do_not_matter(paths in vec(path(), 1..12), added in vec("[a-z]{1,6}", 1..4)) {
    prop_assume!(!added.iter().any(|segment| segment == "src"));
    let deeper = |path: &String| match path.split_once('/') {
      | Some((root, rest)) => format!("{root}/{}/{rest}", added.join("/")),
      | None => path.clone(),
    };
    prop_assert_eq!(roles(&paths.iter().map(deeper).collect::<Vec<_>>()), roles(&paths));
  }

  #[test]
  fn the_order_of_the_paths_does_not_matter(paths in vec(path(), 1..12)) {
    let reversed: Vec<_> = paths.iter().rev().cloned().collect();
    let mut expected = roles(&paths);
    expected.reverse();
    prop_assert_eq!(roles(&reversed), expected);
  }

  #[test]
  fn a_gap_is_reported_exactly_when_a_root_has_no_source(paths in vec(path(), 0..8)) {
    let sources: BTreeSet<_> =
      paths.iter().filter(|path| admitted(path, &paths) != [Role::Outside]).filter_map(|path| path.split('/').next()).collect();
    let result = classify(&tracked(&paths));
    let gap = ROOTS.into_iter().find(|(_, name)| !sources.contains(name));
    prop_assert_eq!(result.err(), gap.map(|(root, name)| {
      if paths.iter().any(|path| path.starts_with(&format!("{name}/"))) {
        InventoryGap::NoRustSource(root)
      } else {
        InventoryGap::MissingRoot(root)
      }
    }));
  }

  #[test]
  fn any_bytes_are_classified(paths in vec(bytes(), 0..60)) {
    let all: Vec<_> = paths.iter().cloned().map(TrackedPath::new).chain(tracked(&BASELINE)).collect();
    prop_assert_eq!(classify(&all).map(|roles| roles.len()), Ok(all.len()));
    let mut found = violations(&paths);
    found.sort();
    prop_assert_eq!(found, over_the_limits(&paths.iter().map(|path| text(path)).collect::<Vec<_>>()));
  }
}
