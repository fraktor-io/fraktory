//! Integration tests for `scripts/mutate-model-changes.sh`.
//!
//! Each test creates an isolated temporary git repository with a base commit, applies one change
//! (a file edit, an empty commit, or a `git mv`), runs `scripts/mutate-model-changes.sh`, and
//! verifies exit code 0 and the exact `true` or `false` decision on stdout.

use std::{
  env,
  fs::{self, OpenOptions},
  io::Write,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::{
    atomic::{AtomicUsize, Ordering},
    Mutex, PoisonError,
  },
};

static NEXT_REPO_ID: AtomicUsize = AtomicUsize::new(0);
// `scripts/mutate-model-changes.sh` rebuilds and execs `$repo_root/target/debug/xtask`,
// so concurrent invocations can race on binary replacement (`ENOENT`).
static SCRIPT_LOCK: Mutex<()> = Mutex::new(());

const BASE_FILES: &[&str] = &[
  "docs/testing.md",
  "README.md",
  "models/attractor/value_rules.qnt",
  "models/attractor/other.qnt",
  "xtask/Cargo.toml",
  "scripts/mutate-model-changes.sh",
  "scripts/verify-lean.sh",
  "crates/fraktory-domain/tests/value_rules_mbt.rs",
  "crates/fraktory-domain/tests/shape.rs",
  "crates/fraktory-domain/src/attractor.rs",
  "crates/fraktory-domain/src/attractor/timeout.rs",
  "crates/fraktory-domain/src/lib.rs",
  "crates/fraktory-tool-decision/tests/gate_mbt.rs",
  "crates/fraktory-tool-decision/src/gate.rs",
  "crates/fraktory-tool-decision/src/gate/decide.rs",
  "crates/fraktory-tool-decision/src/commit_message.rs",
  "crates/fraktory-tool-decision/src/mutate_model.rs",
  "crates/fraktory-tool-decision/src/mutate_model/judge.rs",
  "crates/fraktory-tool-decision/src/mutate_model/changes/decide.rs",
  "crates/fraktory-tool-decision/tests/mutate_model_mbt.rs",
  "crates/quint-lean/src/json.rs",
  "xtask/src/mutate_model.rs",
  "xtask/src/mutate_model/changes.rs",
  "xtask/src/quint_lean.rs",
  "xtask/src/main.rs",
  "xtask/src/merge_pr.rs",
  ".github/workflows/ci.yml",
  ".github/workflows/main-pr-ci.yml",
  ".github/actions/quint-evaluator/action.yml",
  "mise.toml",
];

fn repo_root() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root").to_path_buf()
}

struct TempDir {
  path: PathBuf,
}

impl Drop for TempDir {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.path);
  }
}

impl TempDir {
  fn new() -> Self {
    let id = NEXT_REPO_ID.fetch_add(1, Ordering::Relaxed);
    let path = env::temp_dir().join(format!("xtask-mutate-model-changes-{}-{id}", std::process::id()));
    let _ = fs::remove_dir_all(&path);
    fs::create_dir_all(&path).expect("create temporary repository directory");
    Self { path }
  }
}

struct TempRepo {
  dir: TempDir,
  base: String,
}

impl TempRepo {
  fn new() -> Self {
    let dir = TempDir::new();
    git(&dir.path, &["init", "-q", "-b", "main"]);
    git(&dir.path, &["config", "user.email", "test@example.com"]);
    git(&dir.path, &["config", "user.name", "test"]);
    for rel in BASE_FILES {
      let file = dir.path.join(rel);
      if let Some(parent) = file.parent() {
        fs::create_dir_all(parent).expect("create parent directory");
      }
      fs::write(&file, "base\n").expect("write base file");
    }
    for file in definition_files().lines() {
      let json = definition(file);
      let package = json["package"].as_str().unwrap_or("fraktory-domain");
      let mbt = format!("crates/{package}/tests/{}.rs", json["test"].as_str().unwrap());
      for path in json["targets"].as_array().unwrap().iter().map(|t| t.as_str().unwrap()).chain([
        json["spec"].as_str().unwrap(),
        &mbt,
        file,
      ]) {
        assert!(Path::new(path).components().all(|part| matches!(part, std::path::Component::Normal(_))));
        let dest = dir.path.join(path);
        if repo_root().join(path).is_dir() {
          fs::create_dir_all(dest).unwrap();
        } else {
          fs::create_dir_all(dest.parent().unwrap()).unwrap();
          if path == file {
            fs::copy(repo_root().join(path), dest).unwrap();
          } else {
            fs::write(dest, "base\n").unwrap();
          }
        }
      }
    }
    git(&dir.path, &["add", "-A"]);
    git(&dir.path, &["-c", "commit.gpgsign=false", "commit", "-q", "-m", "base"]);
    let base = git_stdout(&dir.path, &["rev-parse", "HEAD"]);
    Self { dir, base }
  }

  fn commit_changes(&self, message: &str, files: &[&str]) {
    for rel in files {
      let file = self.dir.path.join(rel);
      if let Some(parent) = file.parent() {
        fs::create_dir_all(parent).expect("create parent directory");
      }
      let mut handle = OpenOptions::new().create(true).append(true).open(&file).expect("open target file");
      handle.write_all(if rel.ends_with(".json") { b"\n" } else { b"changed\n" }).expect("append change");
    }
    git(&self.dir.path, &["add", "-A"]);
    git(&self.dir.path, &["-c", "commit.gpgsign=false", "commit", "-q", "--allow-empty", "-m", message]);
  }

  fn git_mv_and_commit(&self, from: &str, to: &str, message: &str) {
    git(&self.dir.path, &["mv", from, to]);
    git(&self.dir.path, &["-c", "commit.gpgsign=false", "commit", "-q", "-m", message]);
  }

  fn run_script(&self, event: &str, base: &str) -> Output {
    let _guard = SCRIPT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    Command::new("bash")
      .arg(repo_root().join("scripts/mutate-model-changes.sh"))
      .args([event, base])
      .current_dir(&self.dir.path)
      .output()
      .expect("run scripts/mutate-model-changes.sh")
  }

  fn assert_decision(&self, want: bool, event: &str, base: &str) {
    let output = self.run_script(event, base);
    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(
      output.status.code(),
      Some(0),
      "expected exit code 0 for event={event} base={base}\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    let expected = format!("{want}\n");
    assert_eq!(
      stdout.as_ref(),
      expected,
      "unexpected decision for event={event} base={base}\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
  }
}

fn git(dir: &Path, args: &[&str]) {
  let output = Command::new("git").args(args).current_dir(dir).output().expect("run git");
  assert!(
    output.status.success(),
    "git {:?} failed (status {:?})\nstdout:\n{}\nstderr:\n{}",
    args,
    output.status.code(),
    String::from_utf8_lossy(&output.stdout),
    String::from_utf8_lossy(&output.stderr)
  );
}

fn git_stdout(dir: &Path, args: &[&str]) -> String {
  let output = Command::new("git").args(args).current_dir(dir).output().expect("run git");
  assert!(
    output.status.success(),
    "git {:?} failed (status {:?})\nstderr:\n{}",
    args,
    output.status.code(),
    String::from_utf8_lossy(&output.stderr)
  );
  String::from_utf8_lossy(&output.stdout).trim().to_owned()
}

fn assert_case(want: bool, event: &str, label: &str, files: &[&str]) {
  let repo = TempRepo::new();
  repo.commit_changes(label, files);
  repo.assert_decision(want, event, &repo.base);
}

#[test]
fn pull_request_docs_only_skips() {
  assert_case(false, "pull_request", "docs only", &["docs/testing.md", "README.md"]);
}

#[test]
fn pull_request_unrelated_rust_and_lean_tools_skips() {
  assert_case(
    false,
    "pull_request",
    "unrelated rust and lean tools",
    &[
      "crates/fraktory-domain/tests/shape.rs",
      "scripts/verify-lean.sh",
      ".github/workflows/main-pr-ci.yml",
      "crates/fraktory-tool-decision/src/commit_message.rs",
      "xtask/src/merge_pr.rs",
      "crates/fraktory-tool-decision/tests/mutate_model.rs",
    ],
  );
}

#[test]
fn pull_request_no_changes_skips() {
  assert_case(false, "pull_request", "no changes", &[]);
}

#[test]
fn pull_request_models_qnt_runs() {
  assert_case(true, "pull_request", "models qnt edit", &["models/attractor/value_rules.qnt"]);
}

#[test]
fn pull_request_unreferenced_qnt_skips() {
  assert_case(false, "pull_request", "new qnt", &["models/attractor/new_rules.qnt"]);
}

#[test]
fn pull_request_mutant_definition_runs() {
  assert_case(true, "pull_request", "mutant definition", &["models/attractor/value_rules.mutants.json"]);
}

#[test]
fn pull_request_mutant_definition_outside_models_skips() {
  assert_case(false, "pull_request", "mutant definition outside models", &["other/extra.mutants.json"]);
}

#[test]
fn pull_request_mutate_model_decision_module_runs() {
  assert_case(
    true,
    "pull_request",
    "mutate model decision module",
    &["crates/fraktory-tool-decision/src/mutate_model.rs"],
  );
}

#[test]
fn pull_request_mutate_model_judge_runs() {
  assert_case(true, "pull_request", "mutate model judge", &["crates/fraktory-tool-decision/src/mutate_model/judge.rs"]);
}

#[test]
fn pull_request_mutate_model_changes_decide_runs() {
  assert_case(
    true,
    "pull_request",
    "mutate model changes decide",
    &["crates/fraktory-tool-decision/src/mutate_model/changes/decide.rs"],
  );
}

#[test]
fn pull_request_xtask_mutate_model_runs() {
  assert_case(true, "pull_request", "xtask mutate model", &["xtask/src/mutate_model.rs"]);
}

#[test]
fn pull_request_xtask_mutate_model_changes_runs() {
  assert_case(true, "pull_request", "xtask mutate model changes", &["xtask/src/mutate_model/changes.rs"]);
}

#[test]
fn pull_request_xtask_quint_lean_root_resolution_runs() {
  assert_case(true, "pull_request", "xtask quint lean", &["xtask/src/quint_lean.rs"]);
}

#[test]
fn pull_request_xtask_main_dispatch_runs() {
  assert_case(true, "pull_request", "xtask main", &["xtask/src/main.rs"]);
}

#[test]
fn pull_request_quint_lean_json_runs() {
  assert_case(true, "pull_request", "quint lean json", &["crates/quint-lean/src/json.rs"]);
}

#[test]
fn pull_request_mutate_model_changes_script_runs() {
  assert_case(true, "pull_request", "mutate model changes script", &["scripts/mutate-model-changes.sh"]);
}

#[test]
fn pull_request_value_rules_mbt_driver_runs() {
  assert_case(true, "pull_request", "value rules mbt driver", &["crates/fraktory-domain/tests/value_rules_mbt.rs"]);
}

#[test]
fn pull_request_attractor_module_runs() {
  assert_case(true, "pull_request", "attractor module", &["crates/fraktory-domain/src/attractor.rs"]);
}

#[test]
fn pull_request_attractor_value_object_runs() {
  assert_case(true, "pull_request", "attractor value object", &["crates/fraktory-domain/src/attractor/timeout.rs"]);
}

#[test]
fn pull_request_gate_mbt_driver_runs() {
  assert_case(true, "pull_request", "gate mbt driver", &["crates/fraktory-tool-decision/tests/gate_mbt.rs"]);
}

#[test]
fn pull_request_gate_module_runs() {
  assert_case(true, "pull_request", "gate module", &["crates/fraktory-tool-decision/src/gate.rs"]);
}

#[test]
fn pull_request_gate_decide_runs() {
  assert_case(true, "pull_request", "gate decide", &["crates/fraktory-tool-decision/src/gate/decide.rs"]);
}

#[test]
fn pull_request_ci_workflow_runs() {
  assert_case(true, "pull_request", "ci.yml", &[".github/workflows/ci.yml"]);
}

#[test]
fn pull_request_quint_evaluator_action_runs() {
  assert_case(true, "pull_request", "quint evaluator action", &[".github/actions/quint-evaluator/action.yml"]);
}

#[test]
fn pull_request_mise_toml_runs() {
  assert_case(true, "pull_request", "mise.toml", &["mise.toml"]);
}

#[test]
fn merge_group_models_runs() {
  assert_case(true, "merge_group", "merge_group models", &["models/attractor/value_rules.qnt"]);
}

#[test]
fn merge_group_docs_only_runs() {
  assert_case(true, "merge_group", "merge_group docs only", &["docs/testing.md"]);
}

#[test]
fn push_docs_only_runs() {
  assert_case(true, "push", "push docs only", &["docs/testing.md"]);
}

#[test]
fn workflow_dispatch_docs_only_runs() {
  assert_case(true, "workflow_dispatch", "workflow_dispatch docs only", &["docs/testing.md"]);
}

#[test]
fn schedule_docs_only_runs() {
  assert_case(true, "schedule", "schedule docs only", &["docs/testing.md"]);
}

#[test]
fn pull_request_git_mv_out_of_target_runs() {
  let repo = TempRepo::new();
  repo.git_mv_and_commit("crates/fraktory-domain/src/attractor/timeout.rs", "docs/timeout.rs", "move out of models");
  repo.assert_decision(true, "pull_request", &repo.base);
}

#[test]
fn pull_request_empty_base_runs() {
  let repo = TempRepo::new();
  repo.commit_changes("pull_request without base", &["docs/testing.md"]);
  repo.assert_decision(true, "pull_request", "");
}

#[test]
fn pull_request_zero_base_runs() {
  let repo = TempRepo::new();
  repo.commit_changes("pull_request with zero base", &["docs/testing.md"]);
  repo.assert_decision(true, "pull_request", "0000000000000000000000000000000000000000");
}

#[test]
fn pull_request_workflow_alone_runs() {
  assert_case(true, "pull_request", "workflow", &["crates/fraktory-tool-decision/src/workflow/a.rs"]);
}

#[test]
fn pull_request_req_trace_alone_runs() {
  assert_case(true, "pull_request", "req_trace", &["crates/fraktory-tool-decision/src/req_trace/a.rs"]);
}

#[test]
fn pull_request_local_gate_alone_runs() {
  assert_case(true, "pull_request", "local_gate", &["crates/fraktory-tool-decision/src/local_gate/a.rs"]);
}

#[test]
fn pull_request_quint_lean_alone_runs() {
  assert_case(true, "pull_request", "quint_lean", &["crates/fraktory-tool-decision/src/quint_lean/a.rs"]);
}

fn definition_files() -> String {
  git_stdout(&repo_root(), &["ls-files", "models/*.mutants.json"])
}

fn definition(file: &str) -> serde_json::Value {
  serde_json::from_slice(&fs::read(repo_root().join(file)).unwrap()).unwrap()
}

#[test]
fn definition_paths_cover_direct_driver_imports() {
  let files = definition_files();
  assert!(!files.is_empty());
  for file in files.lines() {
    let json = definition(file);
    let package = json["package"].as_str().unwrap_or("fraktory-domain");
    let test = json["test"].as_str().unwrap();
    let driver = fs::read_to_string(repo_root().join(format!("crates/{package}/tests/{test}.rs"))).unwrap();
    let prefix = format!("use {}::", package.replace('-', "_"));
    let mut checked = false;
    for imports in driver.split(&prefix).skip(1) {
      let tree = imports.split(';').next().unwrap();
      // 現在の driver は crate::module::{...} または crate::{module::item, ...} を使う。
      let branches: Vec<_> = if tree.starts_with('{') {
        tree
          .lines()
          .filter_map(|line| line.strip_prefix("  "))
          .filter(|l| !l.starts_with(' ') && l.contains("::"))
          .collect()
      } else {
        vec![tree]
      };
      for branch in branches {
        let module = branch.split("::{").next().unwrap();
        let module = if module == branch { branch.rsplit_once("::").unwrap().0 } else { module };
        let path = format!("crates/{package}/src/{}", module.replace("::", "/"));
        for source in [format!("{path}.rs"), path] {
          if repo_root().join(&source).exists() {
            checked = true;
            assert!(
              json["targets"].as_array().unwrap().iter().any(|t| Path::new(&source).starts_with(t.as_str().unwrap())),
              "{file} misses {source}"
            );
          }
        }
      }
    }
    assert!(checked, "{file}: {test} の参照を確認できない");
  }
}

#[test]
fn invalid_definitions_never_print_a_skip_decision() {
  let repo = TempRepo::new();
  let file = "models/attractor/value_rules.mutants.json";
  let path = repo.dir.path.join(file);
  let mut json = definition(file);
  json.as_object_mut().unwrap().remove("targets");
  let missing = json.to_string();
  json["targets"] = serde_json::json!(["absent.rs"]);
  for invalid in [missing.into_bytes(), json.to_string().into_bytes(), vec![0xff], vec![b'{']] {
    fs::write(&path, invalid).unwrap();
    let output = repo.run_script("pull_request", &repo.base);
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    assert!(String::from_utf8_lossy(&output.stderr).contains(file));
  }
}

#[test]
fn pull_request_mutation_driver_runs() {
  assert_case(true, "pull_request", "driver", &["crates/fraktory-tool-decision/tests/mutate_model_mbt.rs"]);
}

#[test]
fn every_discovered_driver_appears_in_the_changed_files() {
  let repo = TempRepo::new();
  let files = definition_files();
  let drivers: Vec<_> = files
    .lines()
    .map(|file| {
      let json = definition(file);
      let package = json["package"].as_str().unwrap_or("fraktory-domain");
      format!("crates/{package}/tests/{}.rs", json["test"].as_str().unwrap())
    })
    .collect();
  repo.commit_changes("drivers", &drivers.iter().map(String::as_str).collect::<Vec<_>>());
  let output = repo.run_script("pull_request", &repo.base);
  let stderr = String::from_utf8_lossy(&output.stderr);
  assert!(output.status.success(), "{stderr}");
  assert_eq!(output.stdout, b"true\n");
  for driver in drivers {
    assert!(stderr.lines().any(|line| line.trim() == format!("{driver:?}")), "{driver} がない\n{stderr}");
  }
}

#[test]
fn empty_definition_directory_fails_instead_of_skipping() {
  let repo = TempRepo::new();
  for file in definition_files().lines() {
    fs::remove_file(repo.dir.path.join(file)).unwrap();
  }
  let output = repo.run_script("pull_request", &repo.base);
  assert_eq!(output.status.code(), Some(1));
  assert!(output.stdout.is_empty());
  assert!(String::from_utf8_lossy(&output.stderr).contains("*.mutants.json"));
}

fn selection(repo: &TempRepo, event: &str, base: &str) -> Vec<String> {
  let output = repo.dir.path.join(".git/selected");
  let result = Command::new(env!("CARGO_BIN_EXE_xtask"))
    .args(["mutate-model-changes", event, base])
    .arg(&output)
    .current_dir(&repo.dir.path)
    .output()
    .unwrap();
  let log = String::from_utf8(result.stderr).unwrap();
  assert!(result.status.success(), "{log}");
  let paths = fs::read_to_string(output).unwrap();
  let selected: Vec<_> = paths.split_terminator('\0').map(str::to_owned).collect();
  assert_eq!(result.stdout, format!("{}\n", !selected.is_empty()).as_bytes());
  for file in definition_files().lines() {
    let action = if selected.iter().any(|p| p == file) { "run" } else { "skip" };
    assert!(log.contains(&format!("{action} {file}: ")), "{log}");
  }
  selected
}

#[test]
fn selects_only_the_definitions_that_read_the_changed_files() {
  for (path, names) in [
    ("models/attractor/types.qnt", vec!["value_rules"]),
    ("models/tooling/gate.qnt", vec!["gate"]),
    ("models/tooling/local_gate.mutants.json", vec!["local_gate"]),
    ("crates/fraktory-tool-decision/tests/workflow_gate_veil_mbt.rs", vec!["workflow"]),
    ("crates/fraktory-tool-decision/src/workflow/required.rs", vec!["thread_fix_commits", "workflow", "workflow_ops"]),
    (
      "crates/fraktory-tool-decision/src/workflow/bytes.rs",
      vec!["bug_pr_mbt", "thread_fix_commits", "workflow", "workflow_ops"],
    ),
    (
      "crates/fraktory-tool-decision/src/mutate_model/changes/relevant.rs",
      vec![
        "license_check",
        "license_definition",
        "license_permits",
        "local_gate",
        "merge_pr",
        "mutate_model",
        "workflow",
        "workflow_ops",
      ],
    ),
    (
      "crates/fraktory-tool-decision/src/gate/bytes.rs",
      vec![
        "gate",
        "license_check",
        "license_definition",
        "license_permits",
        "local_gate",
        "merge_pr",
        "mutate_model",
        "workflow",
        "workflow_ops",
      ],
    ),
    ("docs/testing.md", vec![]),
  ] {
    let repo = TempRepo::new();
    repo.commit_changes("one change", &[path]);
    let selected = selection(&repo, "pull_request", &repo.base);
    assert_eq!(selected.len(), names.len(), "{path}: {selected:?}");
    for name in names {
      assert!(selected.iter().any(|p| p.ends_with(&format!("/{name}.mutants.json"))), "{path}: {selected:?}");
    }
  }
}

#[test]
fn common_inputs_and_missing_comparisons_select_every_definition() {
  let repo = TempRepo::new();
  let files = definition_files();
  let all: Vec<_> = files.lines().collect();
  for event in ["push", "workflow_dispatch", "schedule"] {
    assert_eq!(selection(&repo, event, &repo.base), all);
  }
  assert_eq!(selection(&repo, "pull_request", ""), all);
  // The base remains a commit but HEAD cannot be diffed.
  git(&repo.dir.path, &["symbolic-ref", "HEAD", "refs/heads/unborn"]);
  assert_eq!(selection(&repo, "pull_request", &repo.base), all);
  git(&repo.dir.path, &["symbolic-ref", "HEAD", "refs/heads/main"]);
  repo.commit_changes("common", &["Cargo.lock"]);
  assert_eq!(selection(&repo, "pull_request", &repo.base), all);
}

#[test]
fn ci_requires_a_successful_explicit_decision_consistent_with_the_list() {
  let ci = fs::read_to_string(repo_root().join(".github/workflows/ci.yml")).unwrap();
  let (_, step) = ci.split_once("      - name: Select mutation definitions\n").unwrap();
  let (_, body) = step.split_once("        run: |\n").unwrap();
  let (script, _) = body.split_once("\n      - ").unwrap();
  let dir = TempDir::new();
  fs::create_dir(dir.path.join("scripts")).unwrap();
  let stub = dir.path.join("scripts/mutate-model-changes.sh");
  fs::write(&stub, "#!/bin/sh\nprintf '%s' \"$LIST\" > \"$5\"\nprintf '%s\\n' \"$ANSWER\"\nexit \"$STATUS\"\n")
    .unwrap();
  use std::os::unix::fs::PermissionsExt;
  fs::set_permissions(stub, fs::Permissions::from_mode(0o755)).unwrap();
  for (answer, list, status, valid) in [
    ("true", "a", "0", true),
    ("false", "", "0", true),
    ("true", "", "0", false),
    ("false", "a", "0", false),
    ("false", "", "1", false),
    ("", "", "0", false),
    ("unknown", "", "0", false),
    ("noise\nfalse", "", "0", false),
  ] {
    let output = Command::new("bash")
      .args(["-ec", script])
      .current_dir(&dir.path)
      .env("RUNNER_TEMP", &dir.path)
      .env("GITHUB_OUTPUT", dir.path.join("out"))
      .env("ANSWER", answer)
      .env("LIST", list)
      .env("STATUS", status)
      .output()
      .unwrap();
    assert_eq!(output.status.success(), valid, "{answer:?} {list:?} {status}: {output:?}");
  }
}

#[test]
fn real_definitions_partition_exclusively_into_attractor_and_tooling_and_fail_closed_on_unknown() {
  use std::collections::BTreeSet;

  use fraktory_tool_decision::mutate_model::changes::MutationGroup;

  let all_text = definition_files();
  let all: BTreeSet<String> = all_text.lines().map(str::to_owned).collect();
  assert!(!all.is_empty(), "expected at least one models/**/*.mutants.json");

  let mut attractor = BTreeSet::new();
  let mut tooling = BTreeSet::new();
  let mut unclassified = Vec::new();
  for path in &all {
    match MutationGroup::classify_definition_path(path.as_bytes()) {
      | Some(MutationGroup::Attractor) => {
        attractor.insert(path.clone());
      },
      | Some(MutationGroup::Tooling) => {
        tooling.insert(path.clone());
      },
      | None => unclassified.push(path.clone()),
    }
  }
  assert!(unclassified.is_empty(), "unclassified definitions: {unclassified:?}");
  assert!(!attractor.is_empty(), "attractor group must be non-empty");
  assert!(!tooling.is_empty(), "tooling group must be non-empty");
  assert!(attractor.is_disjoint(&tooling), "attractor and tooling must be disjoint");
  let union: BTreeSet<String> = attractor.union(&tooling).cloned().collect();
  assert_eq!(union, all, "union of attractor and tooling must equal all discovered definitions");

  // End-to-end check through scripts/mutate-model-changes.sh --group <group>.
  let repo = TempRepo::new();
  let select_group = |group: &str| -> Output {
    let _guard = SCRIPT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let out = repo.dir.path.join(format!("selected-{group}"));
    Command::new("bash")
      .arg(repo_root().join("scripts/mutate-model-changes.sh"))
      .args(["--group", group, "push", &repo.base])
      .arg(&out)
      .current_dir(&repo.dir.path)
      .output()
      .expect("run scripts/mutate-model-changes.sh --group")
  };
  let attr_out = select_group("attractor");
  assert!(attr_out.status.success(), "stderr: {}", String::from_utf8_lossy(&attr_out.stderr));
  let attr_selected: BTreeSet<String> = fs::read(repo.dir.path.join("selected-attractor"))
    .unwrap()
    .split(|b| *b == 0)
    .filter(|p| !p.is_empty())
    .map(|p| String::from_utf8(p.to_vec()).unwrap())
    .collect();
  assert_eq!(attr_selected, attractor);

  let tool_out = select_group("tooling");
  assert!(tool_out.status.success(), "stderr: {}", String::from_utf8_lossy(&tool_out.stderr));
  let tool_selected: BTreeSet<String> = fs::read(repo.dir.path.join("selected-tooling"))
    .unwrap()
    .split(|b| *b == 0)
    .filter(|p| !p.is_empty())
    .map(|p| String::from_utf8(p.to_vec()).unwrap())
    .collect();
  assert_eq!(tool_selected, tooling);

  // Negative control 1: unknown group fails closed.
  let bad_group = select_group("unknown");
  assert!(!bad_group.status.success(), "unknown group must fail closed");

  // Negative control 2: unclassified definition under models/other/ fails closed for both groups.
  let other_dir = repo.dir.path.join("models/other");
  fs::create_dir_all(&other_dir).unwrap();
  fs::write(other_dir.join("foo.mutants.json"), "{}").unwrap();
  for group in ["attractor", "tooling"] {
    let failed = select_group(group);
    assert!(!failed.status.success(), "unclassified definition must fail closed for --group {group}");
    assert!(
      String::from_utf8_lossy(&failed.stderr).contains("models/other/foo.mutants.json"),
      "stderr: {}",
      String::from_utf8_lossy(&failed.stderr)
    );
  }
}

#[cfg(unix)]
#[test]
fn non_utf8_mutants_filename_fails_closed_for_mutate_model_changes_group() {
  use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

  let repo = TempRepo::new();
  let other_dir = repo.dir.path.join("models/other");
  fs::create_dir_all(&other_dir).unwrap();
  let non_utf8 = other_dir.join(OsStr::from_bytes(b"\xffbad.mutants.json"));
  match fs::write(&non_utf8, "{}") {
    | Ok(()) => {},
    // macOS APFS rejects non-UTF-8 filenames at the filesystem layer (EILSEQ).
    | Err(err) if err.raw_os_error() == Some(92) => return,
    | Err(err) => panic!("failed to create non-UTF-8 fixture: {err}"),
  }
  for group in ["attractor", "tooling"] {
    let _guard = SCRIPT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    let out = repo.dir.path.join(format!("selected-non-utf8-{group}"));
    let failed = Command::new("bash")
      .arg(repo_root().join("scripts/mutate-model-changes.sh"))
      .args(["--group", group, "push", &repo.base])
      .arg(&out)
      .current_dir(&repo.dir.path)
      .output()
      .expect("run scripts/mutate-model-changes.sh --group");
    assert!(!failed.status.success(), "--group {group} must fail closed on non-UTF-8 .mutants.json");
    assert!(
      String::from_utf8_lossy(&failed.stderr).contains("UTF-8 でないパス"),
      "stderr: {}",
      String::from_utf8_lossy(&failed.stderr)
    );
  }
}
