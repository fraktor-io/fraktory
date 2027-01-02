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

/// The violations of `paths` in a repository that also tracks [`BASELINE`]: each directory with its members in order.
fn violations<S: AsRef<str>>(paths: &[S]) -> Vec<(String, Vec<String>)> {
  let mut all: Vec<_> = paths.iter().map(AsRef::as_ref).collect();
  all.extend(BASELINE);
  let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).expect("the paths are UTF-8");
  let named = |violation: &CohesionViolation| {
    assert_eq!(violation.count(), violation.members().len());
    (text(violation.directory()), violation.members().iter().map(|path| text(path.as_bytes())).collect())
  };
  find_violations(&tracked(&all)).expect("every root has a source").iter().map(named).collect()
}

#[test]
fn a_directory_holds_up_to_twenty_leaves() {
  for directory in ["crates/a/src", "crates/a/b/src/node", "tools/a/src", "xtask/src"] {
    for count in [0, 1, 19, 20] {
      assert_eq!(violations(&leaves(directory, count)), [], "{directory} {count}");
    }
    for count in [21, 22] {
      let leaves = leaves(directory, count);
      assert_eq!(violations(&leaves), [(directory.to_owned(), leaves.clone())], "{directory} {count}");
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
    let expected = [("crates/a/src".to_owned(), first.clone()), (other.to_owned(), second.clone())];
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
    assert_eq!(violations(&paths), [("crates/a/src".to_owned(), paths.clone())], "{stem}");
  }
}

#[test]
fn a_parent_is_not_a_leaf_of_its_directory() {
  let mut paths = leaves("crates/a/src", 21);
  paths.push("crates/a/src/foo.rs".to_owned());
  assert_eq!(violations(&paths), [("crates/a/src".to_owned(), paths.clone())]);
  paths.push("crates/a/src/foo/README.md".to_owned());
  assert_eq!(violations(&paths), [("crates/a/src".to_owned(), paths[..21].to_vec())]);
  paths.push("crates/a/src/leaf0/README.md".to_owned());
  assert_eq!(violations(&paths), []);
}

#[test]
fn a_repeated_path_counts_again() {
  let paths = [leaves("crates/a/src", 20), leaves("crates/a/src", 1)].concat();
  assert_eq!(violations(&paths), [("crates/a/src".to_owned(), paths.clone())]);
}

#[test]
fn a_gap_comes_before_the_violations() {
  let over = leaves("crates/a/src", 21);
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

/// The directories over the limit with their members, counted from the roles of [`admitted`] instead of `classify`.
fn over_the_limit(paths: &[String]) -> BTreeMap<String, BTreeSet<String>> {
  let all: Vec<_> = paths.iter().cloned().chain(BASELINE.map(str::to_owned)).collect();
  let mut directories = BTreeMap::<_, BTreeSet<_>>::new();
  for path in all.iter().filter(|path| admitted(path, &all) == [Role::Leaf]) {
    let (directory, _) = path.rsplit_once('/').expect("a leaf lies in a src directory");
    directories.entry(directory.to_owned()).or_default().insert(path.clone());
  }
  directories.retain(|_, members| members.len() >= 21);
  directories
}

/// Each path once, in any order: a few directories around the limit, and other paths that can turn leaves into parents.
fn crowded() -> impl Strategy<Value = Vec<String>> {
  let directory =
    select(vec!["crates/a/src", "crates/a/src/foo", "crates/b/src", "tools/a/src", "xtask/src", "docs/src"]);
  let counts = vec((directory, 18_usize..24), 1..4);
  let note = (select(vec!["crates/a/src", "xtask/src"]), 0_usize..24)
    .prop_map(|(directory, i)| format!("{directory}/leaf{i}/README.md"));
  (counts, vec(note, 0..3), vec(path(), 0..12))
    .prop_map(|(counts, notes, others)| {
      let leaves = counts.into_iter().flat_map(|(directory, count)| leaves(directory, count));
      let paths: BTreeSet<_> = leaves.chain(notes).chain(others).filter(|path| !BASELINE.contains(&&**path)).collect();
      paths.into_iter().collect::<Vec<_>>()
    })
    .prop_shuffle()
}

proptest! {
  #[test]
  fn violations_are_the_directories_over_the_limit_in_any_order(paths in crowded()) {
    let found = violations(&paths);
    let sets: BTreeMap<_, BTreeSet<_>> =
      found.iter().map(|(directory, members)| (directory.clone(), members.iter().cloned().collect())).collect();
    prop_assert_eq!(sets.len(), found.len(), "a directory is reported twice");
    for (directory, members) in &found {
      prop_assert_eq!(members.len(), sets[directory].len(), "a member of {} is listed twice", directory);
    }
    prop_assert_eq!(sets, over_the_limit(&paths));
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
  fn any_bytes_are_classified(paths in vec(vec(any::<u8>(), 0..40), 0..8)) {
    let mut all: Vec<_> = paths.into_iter().map(TrackedPath::new).collect();
    all.extend(tracked(&BASELINE));
    prop_assert_eq!(classify(&all).map(|roles| roles.len()), Ok(all.len()));
    prop_assert_eq!(find_violations(&all), Ok(Vec::new()));
  }
}
