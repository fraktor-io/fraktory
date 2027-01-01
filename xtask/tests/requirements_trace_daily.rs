//! Integration tests of `cargo xtask requirements-trace-daily`, on stubs of `mise` and `gh`. The command must run both
//! checks whatever the first one gives, report them, and never call `gh`: `main-failure-issue.yml` manages the issue.

mod common;

use std::{
  env, fs,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::atomic::{AtomicUsize, Ordering},
};

use common::write_executable;

/// Logs its arguments. A task fails when `FAIL_<task>` is set, with `-` as `_`.
const MISE: &str = r#"#!/bin/sh
printf '%s\n' "$*" >> "$MISE_LOG"
eval "fail=\${FAIL_$(printf '%s' "$2" | tr - _)}"
if [ -n "$fail" ]; then
  echo "checked $2"
  echo "missing | tag in $2" >&2
  exit "$fail"
fi
echo "OK: $2"
"#;

const GH: &str = "#!/bin/sh\nprintf '%s\\n' \"$*\" >> \"$GH_LOG\"\n";

const TRACE: &str = "trace-requirements";
const SPEC: &str = "check-attractor-spec-sections";

struct Fixture(PathBuf);

impl Drop for Fixture {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

impl Fixture {
  fn new() -> Self {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let sequence = COUNTER.fetch_add(1, Ordering::Relaxed);
    let base = env::temp_dir().join(format!("xtask-req-trace-daily-{}-{sequence}", std::process::id()));
    let _ = fs::remove_dir_all(&base);
    fs::create_dir_all(base.join("repo")).expect("mkdir");
    fs::create_dir_all(base.join("bin")).expect("mkdir");
    write_executable(&base.join("bin/mise"), MISE);
    write_executable(&base.join("bin/gh"), GH);
    Self(base)
  }

  fn run(&self, args: &[&str], variables: &[(&str, &str)]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_xtask"))
      .arg("requirements-trace-daily")
      .args(args)
      .current_dir(self.0.join("repo"))
      .env("PATH", format!("{}:/usr/bin:/bin", self.0.join("bin").display()))
      .env("MISE_LOG", self.0.join("mise.log"))
      .env("GH_LOG", self.0.join("gh.log"))
      .env("GITHUB_STEP_SUMMARY", self.0.join("summary"))
      .envs([("GITHUB_ACTIONS", "true"), ("GITHUB_REPOSITORY", "owner/name"), ("GH_TOKEN", "token")])
      .envs(variables.iter().copied())
      .output()
      .expect("xtask runs")
  }

  fn check(&self, variables: &[(&str, &str)]) -> Output {
    self.run(&["--root", self.0.join("repo").to_str().expect("UTF-8 path")], variables)
  }

  fn read(&self, file: &str) -> String {
    fs::read_to_string(self.0.join(file)).unwrap_or_default()
  }
}

#[test]
fn both_checks_run_and_only_two_successes_pass() {
  for (trace, spec, code) in [("", "", 0), ("3", "", 1), ("", "4", 1), ("3", "4", 1)] {
    let fixture = Fixture::new();
    let output = fixture.check(&[("FAIL_trace_requirements", trace), ("FAIL_check_attractor_spec_sections", spec)]);
    let case = format!("{trace:?} {spec:?}: {}", String::from_utf8_lossy(&output.stderr));
    assert_eq!(output.status.code(), Some(code), "{case}");
    assert_eq!(fixture.read("mise.log"), format!("run {TRACE}\nrun {SPEC}\n"), "{case}");
    assert_eq!(fixture.read("gh.log"), "", "{case}");

    let summary = fixture.read("summary");
    assert_eq!(String::from_utf8_lossy(&output.stdout), summary, "{case}");
    assert!(summary.contains("| 検査 | 結果 | 終了コード | 要約 |"), "{case}: {summary}");
    for (task, fail) in [(TRACE, trace), (SPEC, spec)] {
      let (row, excerpt) = if fail.is_empty() {
        (format!("| `{task}` | PASS | 0 | OK: {task} |"), None)
      } else {
        (format!("| `{task}` | FAIL | {fail} | checked {task} |"), Some(format!("missing | tag in {task}")))
      };
      assert!(summary.lines().any(|line| line == row), "{case}: {summary}");
      let heading = format!("### `{task}` の出力抜粋");
      assert_eq!(summary.contains(&heading), excerpt.is_some(), "{case}: {summary}");
      assert!(excerpt.is_none_or(|excerpt| summary.contains(&excerpt)), "{case}: {summary}");
    }
  }
}

#[test]
fn a_check_that_cannot_start_fails() {
  let fixture = Fixture::new();
  let empty = fixture.0.join("empty");
  fs::create_dir(&empty).expect("mkdir");
  let output = fixture.check(&[("PATH", empty.to_str().expect("UTF-8 path"))]);
  assert_eq!(output.status.code(), Some(1), "{}", String::from_utf8_lossy(&output.stderr));
  let summary = fixture.read("summary");
  for task in [TRACE, SPEC] {
    assert!(summary.contains(&format!("| `{task}` | FAIL | - | mise run {task} を起動できない")), "{summary}");
  }
}

#[test]
fn the_options_of_the_former_issue_handling_are_rejected() {
  for args in [&["--dry-run"][..], &["--repo", "owner/name"], &["--run-url", "https://example.com"], &["--root"]] {
    let fixture = Fixture::new();
    assert_eq!(fixture.run(args, &[]).status.code(), Some(2), "{args:?}");
    assert_eq!(fixture.read("mise.log"), "", "{args:?}");
  }
}

/// A second writer would open a duplicate of the issue that `main-failure-issue.yml` opens.
#[test]
fn only_the_main_failure_workflow_may_write_issues() {
  let workflows = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("repository").join(".github/workflows");
  let mut writers = Vec::new();
  for entry in fs::read_dir(workflows).expect("workflows") {
    let path = entry.expect("entry").path();
    let yaml = fs::read_to_string(&path).expect("read a workflow");
    let mut lines = yaml.lines().map(|line| line.split('#').next().unwrap_or_default().trim());
    if lines.any(|line| line == "issues: write" || line == "permissions: write-all") {
      writers.push(path.file_name().expect("file name").to_string_lossy().into_owned());
    }
  }
  assert_eq!(writers, ["main-failure-issue.yml"]);
}
