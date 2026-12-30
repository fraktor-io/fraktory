use fraktory_tool_decision::license_checks::{permits, Definition, LicenseCheck};
use proptest::prelude::*;

#[test]
fn permissions_follow_the_applicable_lists() {
  for dev in [false, true] {
    assert!(permits(true, false, dev));
    assert!(permits(true, true, dev));
    assert_eq!(permits(false, true, dev), dev);
    assert!(!permits(false, false, dev));
  }
}

#[test]
fn selects_checks_for_each_dependency_definition() {
  for (path, rust, npm) in [
    ("Cargo.toml", true, false),
    ("crates/x/Cargo.toml", true, false),
    ("Cargo.lock", true, false),
    ("deny.toml", true, true),
    ("npm-licenses.toml", false, true),
    ("package-lock.json", false, true),
    ("package.json", false, true),
    ("npm-shrinkwrap.json", false, true),
    ("sub/npm-shrinkwrap.json", false, true),
    ("README.md", false, false),
    ("otherCargo.toml", false, false),
    ("Cargo.lock.bak", false, false),
    ("", false, false),
  ] {
    assert_eq!(LicenseCheck::Rust.required(path.as_bytes()), rust, "{path}");
    assert_eq!(LicenseCheck::Npm.required(path.as_bytes()), npm, "{path}");
  }
  let changes = b"\xff/other\0a\n/Cargo.toml\0package.json\0README.md\0";
  assert!(LicenseCheck::Rust.required(changes));
  assert!(LicenseCheck::Npm.required(changes));
}

proptest! {
  #[test]
  fn checks_match_path_components(paths in prop::collection::vec(
    ("[a-z/]{0,10}", prop::sample::select(vec!["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json", "npm-shrinkwrap.json", "deny.toml", "npm-licenses.toml", "README"])), 0..16)) {
    let paths: Vec<_> = paths.into_iter().map(|(prefix, name)| format!("{prefix}{name}")).collect();
    let changes = paths.join("\0");
    let file = |path: &String, names: &[&str]| names.contains(&path.rsplit('/').next().unwrap());
    let rust = paths.iter().any(|p| p == "deny.toml" || file(p, &["Cargo.toml", "Cargo.lock"]));
    let npm = paths.iter().any(|p| p == "deny.toml" || p == "npm-licenses.toml" || file(p, &["package.json", "package-lock.json", "npm-shrinkwrap.json"]));
    prop_assert_eq!(LicenseCheck::Rust.required(changes.as_bytes()), rust);
    prop_assert_eq!(LicenseCheck::Npm.required(changes.as_bytes()), npm);
  }
}

#[test]
fn coverage_requires_root_files_or_workspace_members() {
  let root = ["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json"]
    .map(|p| Definition::from_path(p.as_bytes(), false).unwrap());
  assert_eq!(Definition::first_unsupported(&root), None);
  assert_eq!(Definition::from_path(b"sub/myCargo.toml", false), None);
  for name in ["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json", "npm-shrinkwrap.json"] {
    for member in [false, true] {
      let path = format!("sub/{name}");
      let mut tree = root.to_vec();
      tree.push(Definition::from_path(path.as_bytes(), member).unwrap());
      tree.push(Definition::from_path(b"npm-shrinkwrap.json", false).unwrap());
      assert_eq!(Definition::first_unsupported(&tree), Some(if member && name == "Cargo.toml" { 5 } else { 4 }));
    }
  }
}
