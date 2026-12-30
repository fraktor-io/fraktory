use fraktory_tool_decision::license_checks::{permits, Definition, FileMode, LicenseCheck, TreeEntry};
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
    ("yarn.lock", false, true),
    ("sub/yarn.lock", false, true),
    ("pnpm-lock.yaml", false, true),
    ("sub/pnpm-lock.yaml", false, true),
    ("bun.lock", false, true),
    ("sub/bun.lock", false, true),
    ("deno.lock", false, true),
    ("sub/deno.lock", false, true),
    (".gitmodules", true, true),
    ("sub/.gitmodules", false, false),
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
    ("[a-z/]{0,10}", prop::sample::select(vec!["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json", "npm-shrinkwrap.json", "yarn.lock", "pnpm-lock.yaml", "bun.lock", "deno.lock", "deny.toml", ".gitmodules", "npm-licenses.toml", "README"])), 0..16)) {
    let paths: Vec<_> = paths.into_iter().map(|(prefix, name)| format!("{prefix}{name}")).collect();
    let changes = paths.join("\0");
    let file = |path: &String, names: &[&str]| names.contains(&path.rsplit('/').next().unwrap());
    let shared = paths.iter().any(|p| p == "deny.toml" || p == ".gitmodules");
    let rust = shared || paths.iter().any(|p| file(p, &["Cargo.toml", "Cargo.lock"]));
    let npm = shared || paths.iter().any(|p| p == "npm-licenses.toml" || file(p, &["package.json", "package-lock.json", "npm-shrinkwrap.json", "yarn.lock", "pnpm-lock.yaml", "bun.lock", "deno.lock"]));
    prop_assert_eq!(LicenseCheck::Rust.required(changes.as_bytes()), rust);
    prop_assert_eq!(LicenseCheck::Npm.required(changes.as_bytes()), npm);
  }
}

fn entry(mode: &[u8], path: &str, member: bool) -> TreeEntry {
  TreeEntry::new(FileMode::of(mode), Definition::from_path(path.as_bytes(), member))
}

const ROOT: [&str; 7] =
  ["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json", "deny.toml", "npm-licenses.toml", "README.md"];

#[test]
fn coverage_requires_root_files_or_workspace_members() {
  let root = ROOT.map(|path| entry(b"100644", path, false));
  assert_eq!(TreeEntry::first_unsupported(&root), None);
  assert_eq!(Definition::from_path(b"sub/myCargo.toml", false), None);
  assert_eq!(Definition::from_path(b"sub/deny.toml", false), None);
  for name in ["Cargo.toml", "Cargo.lock", "package.json", "package-lock.json", "npm-shrinkwrap.json"] {
    for member in [false, true] {
      let mut tree = root.to_vec();
      tree.push(entry(b"100644", &format!("sub/{name}"), member));
      tree.push(entry(b"100644", "npm-shrinkwrap.json", false));
      let first = if member && name == "Cargo.toml" { 8 } else { 7 };
      assert_eq!(TreeEntry::first_unsupported(&tree), Some(first), "{name}");
    }
  }
}

#[test]
fn locks_of_other_clients_are_unsupported_at_any_depth() {
  for name in ["yarn.lock", "pnpm-lock.yaml", "bun.lock", "deno.lock"] {
    for path in [name.to_owned(), format!("sub/{name}"), format!("a/b/{name}")] {
      assert_eq!(TreeEntry::first_unsupported(&[entry(b"100644", &path, false)]), Some(0), "{path}");
    }
  }
}

#[test]
fn definitions_and_policies_must_be_regular_files() {
  for path in ROOT {
    let is_definition = path != "README.md";
    for (mode, unsupported) in [("100644", false), ("100755", false), ("120000", is_definition), ("160000", true)] {
      let tree = [entry(b"100644", "README.md", false), entry(mode.as_bytes(), path, true)];
      assert_eq!(TreeEntry::first_unsupported(&tree), unsupported.then_some(1), "{mode} {path}");
    }
  }
}

#[test]
fn only_exact_modes_are_regular_or_submodules() {
  assert_eq!(FileMode::of(b"100644"), FileMode::Regular);
  assert_eq!(FileMode::of(b"100755"), FileMode::Regular);
  assert_eq!(FileMode::of(b"160000"), FileMode::Submodule);
  for mode in ["120000", "040000", "10064", "1006440", "1600000", ""] {
    assert_eq!(FileMode::of(mode.as_bytes()), FileMode::Irregular, "{mode}");
  }
}
