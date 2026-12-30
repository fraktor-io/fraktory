use std::{fs, process::Command};

fn npm(case: &str, package: &str, accepted: bool) {
  npm_with_policy(case, package, accepted, include_str!("../../deny.toml"));
}

fn npm_with_policy(case: &str, package: &str, accepted: bool, policy: &str) {
  let lock = format!(
    r#"{{"lockfileVersion":3,"packages":{{"":{{}},"node_modules/a":{{"license":"MIT"}},"node_modules/a/node_modules/b":{package}}}}}"#
  );
  let (code, report) = check_lock(case, &lock, policy);
  assert_eq!(code, Some(if accepted { 0 } else { 1 }), "{report}");
  if !accepted {
    assert!(report.contains("node_modules/a/node_modules/b"), "{report}");
  }
}

fn check_lock(case: &str, lock: &str, policy: &str) -> (Option<i32>, String) {
  let root = std::env::temp_dir().join(format!("fraktory-{case}-{}", std::process::id()));
  fs::create_dir_all(&root).unwrap();
  assert!(Command::new("git").args(["init", "-q"]).current_dir(&root).status().unwrap().success());
  fs::copy("../npm-licenses.toml", root.join("npm-licenses.toml")).unwrap();
  fs::write(root.join("deny.toml"), policy).unwrap();
  fs::write(root.join("package-lock.json"), lock).unwrap();
  let output = Command::new(env!("CARGO_BIN_EXE_xtask")).current_dir(&root).arg("npm-licenses").output().unwrap();
  fs::remove_dir_all(root).unwrap();
  (output.status.code(), String::from_utf8_lossy(&output.stderr).into_owned())
}

#[test]
fn only_lockfile_versions_with_a_complete_packages_list_are_read() {
  let check = |version: &str| {
    let lock = format!(r#"{{{version}"packages":{{}},"dependencies":{{"b":{{"license":"BUSL-1.1"}}}}}}"#);
    check_lock("version", &lock, include_str!("../../deny.toml"))
  };
  let mut passed = Vec::new();
  for version in ["1", "4", "0", "-2", "2.0", "\"3\"", "null", "[3]"].map(|v| format!("\"lockfileVersion\":{v},")) {
    let (code, report) = check(&version);
    if code != Some(1) || !report.contains("lockfileVersion") {
      passed.push(version);
    }
  }
  let (code, report) = check("");
  if code != Some(1) || !report.contains("lockfileVersion") {
    passed.push("missing".to_owned());
  }
  assert!(passed.is_empty(), "accepted: {passed:?}");
  for version in ["2", "3"] {
    let (code, report) = check(&format!("\"lockfileVersion\":{version},"));
    assert_eq!(code, Some(0), "{version}: {report}");
  }
}

#[test]
fn requirements_include_the_exception_and_the_exact_identifier() {
  let policy = "[licenses]\nallow = ['MIT', 'BSL-1.0', 'Apache-2.0 WITH LLVM-exception']";
  for (license, accepted) in
    [("BSL-1.0", true), ("BUSL-1.1", false), ("Apache-2.0 WITH LLVM-exception", true), ("Apache-2.0", false)]
  {
    npm_with_policy("exact", &format!(r#"{{"license":"{license}"}}"#), accepted, policy);
  }
}

#[test]
fn business_source() {
  npm("busl", r#"{"license":"BUSL-1.1"}"#, false);
}

#[test]
fn missing_license() {
  npm("missing", "{}", false);
}

#[test]
fn expressions() {
  for (expression, accepted) in [
    ("(MIT OR CC0-1.0)", true),
    ("MIT OR BUSL-1.1 AND ISC", true),
    ("(MIT OR Apache-2.0) AND BUSL-1.1", false),
    ("MIT OR", false),
    ("MIT OR (", false),
    ("MIT OR unknown", false),
    ("MIT AND ISC", true),
    ("MIT OR BUSL-1.1", true),
    ("BSL-1.0", false),
    ("Apache-2.0 WITH LLVM-exception", true),
    ("Apache-2.0 WITH Classpath-exception-2.0", false),
    ("Apache-2.0", true),
    ("MPL-2.0", false),
  ] {
    npm("expression", &format!(r#"{{"license":"{expression}"}}"#), accepted);
  }
}

#[test]
fn only_development_dependencies_get_the_two_extra_licenses() {
  for id in ["0BSD", "BlueOak-1.0.0"] {
    for dev in [",\"dev\":false", "", ",\"dev\":\"true\"", ",\"devOptional\":true", ",\"dev\":true"] {
      npm("dev", &format!(r#"{{"license":"{id}"{dev}}}"#), dev == ",\"dev\":true");
    }
  }
  npm("dev", r#"{"dev":true,"license":"BUSL-1.1 AND 0BSD"}"#, false);
}
