//! Integration tests of `xtask quint-changes`, `xtask verify-model --changed`, and the job `Quint models` of `ci.yml`.
//!
//! Each test copies the real `models/` into a temporary repository and replaces `quint` with a stub.

use std::{
  collections::BTreeSet,
  env, fs,
  os::unix::fs::PermissionsExt,
  path::{Path, PathBuf},
  process::{self, Command, Output},
};

const QUINT_STUB: &str = "#!/bin/sh\nprintf '%s\\n' \"$*\" >> \"$LOG_FILE\"\nexit \"${STUB_QUINT_EXIT:-0}\"\n";
const FULL: &str = "すべての Apalache 検査を選んだ";

fn root() -> &'static Path {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root")
}

struct Repo {
  dir: PathBuf,
  base: String,
}

impl Repo {
  fn new(name: &str) -> Self {
    let dir = env::temp_dir().join(format!("xtask-quint-changes-{name}-{}", process::id()));
    let _ = fs::remove_dir_all(&dir);
    let mut repo = Self { dir, base: String::new() };
    let stub = repo.dir.join("bin/quint");
    fs::create_dir_all(repo.dir.join("bin")).expect("bin");
    fs::write(&stub, QUINT_STUB).expect("stub");
    fs::set_permissions(&stub, fs::Permissions::from_mode(0o755)).expect("stub is executable");
    for group in ["attractor", "tooling"] {
      for entry in fs::read_dir(root().join("models").join(group)).expect("models") {
        let path = entry.expect("entry").path();
        let name = path.file_name().expect("name").to_string_lossy().into_owned();
        repo.write(&format!("models/{group}/{name}"), &fs::read_to_string(&path).expect("model"));
      }
    }
    repo.write("xtask/Cargo.toml", "");
    repo.write("docs/note.md", "v1\n");
    repo.git(&["init", "-q", "-b", "main"]);
    repo.commit();
    repo.base = repo.git(&["rev-parse", "HEAD"]);
    repo
  }

  fn work(&self) -> PathBuf {
    self.dir.join("work")
  }

  fn write(&self, path: &str, text: &str) {
    let path = self.work().join(path);
    fs::create_dir_all(path.parent().expect("parent")).expect("directories");
    fs::write(path, text).expect("file is written");
  }

  fn touch(&self, path: &str) {
    let text = fs::read_to_string(self.work().join(path)).unwrap_or_default();
    self.write(path, &format!("{text}\n// changed\n"));
  }

  fn git(&self, args: &[&str]) -> String {
    let output = Command::new("git").args(args).current_dir(self.work()).output().expect("git runs");
    assert!(output.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&output.stderr));
    String::from_utf8_lossy(&output.stdout).trim_end().to_owned()
  }

  fn commit(&self) {
    let identity = ["-c", "user.email=test@example.com", "-c", "user.name=test", "-c", "commit.gpgsign=false"];
    self.git(&["add", "-A"]);
    self.git(&[&identity[..], &["commit", "-q", "-m", "change"]].concat());
  }

  fn back_to_base(&self) {
    self.git(&["reset", "-q", "--hard", &self.base]);
  }

  fn run(&self, args: &[&str], env: &[(&str, &str)]) -> (Output, String, String) {
    let files = [self.dir.join("calls.log"), self.dir.join("github_output")];
    for file in &files {
      let _ = fs::remove_file(file);
    }
    let path = format!("{}:{}", self.dir.join("bin").display(), env::var("PATH").expect("PATH"));
    let output = Command::new(env!("CARGO_BIN_EXE_xtask"))
      .args(args)
      .current_dir(self.work())
      .env("PATH", path)
      .env("LOG_FILE", &files[0])
      .env("GITHUB_OUTPUT", &files[1])
      .env_remove("GITHUB_ACTIONS")
      .env_remove("QUINT_VERIFY_MAX_STEPS")
      .env_remove("QUINT_VERIFY_JOBS")
      .envs(env.iter().copied())
      .output()
      .expect("xtask runs");
    let [calls, github_output] = files.map(|file| fs::read_to_string(file).unwrap_or_default());
    (output, calls, github_output)
  }

  /// What both commands do for the event: the checks that ran, in order, and what `quint-changes` printed. Checks
  /// that `quint-changes` agrees with `verify-model` about whether any check runs.
  fn select(&self, event: &str, pr_base: &str, merge_group_base: &str) -> (Vec<String>, String) {
    let (changes, _, output) = self.run(&["quint-changes", event, pr_base, merge_group_base], &[]);
    assert!(changes.status.success(), "{}", String::from_utf8_lossy(&changes.stderr));
    let (verify, calls, _) = self.run(&["verify-model", "--changed", event, pr_base, merge_group_base], &[]);
    assert!(verify.status.success(), "{}", String::from_utf8_lossy(&verify.stderr));
    let calls: Vec<String> = calls.lines().map(str::to_owned).collect();
    assert_eq!(output, format!("changed={}\n", !calls.is_empty()));
    (calls, String::from_utf8_lossy(&changes.stdout).into_owned())
  }

  fn every_check(&self) -> Vec<String> {
    let (output, calls, _) = self.run(&["verify-model"], &[]);
    assert!(output.status.success());
    calls.lines().map(str::to_owned).collect()
  }

  /// Checks that the change since the base runs every check, for the given reason.
  fn assert_full(&self, reason: &str) {
    let (calls, printed) = self.select("pull_request", &self.base, "");
    assert_eq!(calls, self.every_check(), "{reason}");
    assert!(printed.contains(FULL) && printed.contains(reason), "expected {reason}: {printed}");
  }
}

impl Drop for Repo {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.dir);
  }
}

#[test]
fn a_changed_model_runs_its_checks_and_those_of_its_importers_in_the_usual_order() {
  let repo = Repo::new("dependents");
  let every = repo.every_check();
  assert_eq!(every.len(), 24);
  let attractor = |names: &[&str]| names.iter().map(|name| format!("models/attractor/{name}.qnt")).collect::<Vec<_>>();
  let cases = [
    ("models/attractor/types.qnt", attractor(&["value_rules", "graph", "dot", "pipeline"]), 5),
    ("models/attractor/value_rules.qnt", attractor(&["value_rules", "graph", "dot", "pipeline"]), 5),
    ("models/attractor/graph.qnt", attractor(&["graph", "pipeline"]), 3),
    ("models/attractor/pipeline.qnt", attractor(&["pipeline"]), 2),
    ("models/attractor/dot.qnt", attractor(&["dot"]), 1),
    ("models/tooling/gate.qnt", vec!["models/tooling/gate.qnt".to_owned()], 2),
  ];
  for (changed, models, count) in cases {
    repo.touch(changed);
    repo.commit();
    let expected: Vec<String> =
      every.iter().filter(|call| models.iter().any(|model| call.ends_with(model.as_str()))).cloned().collect();
    assert_eq!(expected.len(), count, "{changed}");
    assert_eq!(repo.select("pull_request", &repo.base, "").0, expected, "{changed}");
    assert_eq!(repo.select("merge_group", "", &repo.base).0, expected, "{changed}");
    repo.back_to_base();
  }
}

#[test]
fn a_new_import_widens_the_selection_without_any_registration() {
  let repo = Repo::new("new-import");
  let gate = fs::read_to_string(repo.work().join("models/tooling/gate.qnt")).expect("gate");
  let body = gate.find("module gate {").expect("module") + "module gate {".len();
  let import = "\n  import dot.* from \"../attractor/dot\"\n";
  repo.write("models/tooling/gate.qnt", &format!("{}{import}{}", &gate[..body], &gate[body..]));
  repo.commit();
  let base = repo.git(&["rev-parse", "HEAD"]);
  repo.touch("models/attractor/dot.qnt");
  repo.commit();
  let (calls, _) = repo.select("pull_request", &base, "");
  let models: BTreeSet<&str> = calls.iter().filter_map(|call| call.rsplit(' ').next()).collect();
  assert_eq!(models, BTreeSet::from(["models/attractor/dot.qnt", "models/tooling/gate.qnt"]));
}

#[test]
fn changes_without_a_model_run_no_check() {
  let repo = Repo::new("none");
  repo.touch("docs/note.md");
  repo.touch("models/tooling/gate.mutants.json");
  repo.commit();
  let (calls, printed) = repo.select("pull_request", &repo.base, "");
  assert!(calls.is_empty(), "{calls:?}");
  assert!(printed.contains("Apalache 検査を選ばない"), "{printed}");
  let (verify, _, _) = repo.run(&["verify-model", "--changed", "merge_group", "", &repo.base], &[]);
  assert!(verify.status.success());
  assert!(String::from_utf8_lossy(&verify.stdout).contains("verify-model: 0/24 件の検査を流す"));
}

#[test]
fn other_events_and_unusable_bases_run_every_check() {
  let repo = Repo::new("bases");
  repo.touch("docs/note.md");
  repo.commit();
  let every = repo.every_check();
  let blob = repo.git(&["rev-parse", "HEAD:docs/note.md"]);
  let zeros = "0".repeat(40);
  let missing = "1".repeat(40);
  for event in ["push", "schedule", "workflow_dispatch", "pull_request_target", ""] {
    let (calls, printed) = repo.select(event, &repo.base, &repo.base);
    assert_eq!(calls, every, "{event}");
    assert!(printed.contains("ほかのイベント"), "{printed}");
  }
  for base in ["", zeros.as_str(), missing.as_str(), blob.as_str(), "not a sha", "--help"] {
    for (event, pr, merge_group) in [("pull_request", base, &*repo.base), ("merge_group", &*repo.base, base)] {
      let (calls, printed) = repo.select(event, pr, merge_group);
      assert_eq!(calls, every, "{event} {base}");
      assert!(printed.contains("比べられる base がない"), "{event} {base}: {printed}");
    }
  }
}

#[test]
fn a_failed_diff_runs_every_check() {
  let repo = Repo::new("diff");
  repo.touch("docs/note.md");
  repo.commit();
  // コミットは残し、その tree だけを消す。cat-file は通り、diff は失敗する。
  let tree = repo.git(&["rev-parse", &format!("{}^{{tree}}", repo.base)]);
  fs::remove_file(repo.work().join(".git/objects").join(&tree[..2]).join(&tree[2..])).expect("loose tree");
  repo.assert_full("変更したファイルの一覧を読めない");
}

#[test]
fn infrastructure_and_unknown_files_run_every_check() {
  let repo = Repo::new("infrastructure");
  for path in ["mise.toml", "xtask/src/quint_verify.rs", ".github/workflows/ci.yml", "models/notes.txt"] {
    repo.touch(path);
    repo.commit();
    repo.assert_full("検査そのものが依存するファイルが変わった");
    repo.back_to_base();
  }
}

#[test]
fn deleted_renamed_and_unregistered_models_run_every_check() {
  let repo = Repo::new("unknown");
  let unknown = "削除されたか、検査が届かない .qnt が変わった";
  repo.write("models/tooling/unregistered.qnt", "module unregistered { val x = 1 }\n");
  repo.commit();
  repo.assert_full(unknown);
  let with_unregistered = repo.git(&["rev-parse", "HEAD"]);
  fs::remove_file(repo.work().join("models/tooling/unregistered.qnt")).expect("removed");
  repo.commit();
  assert_eq!(repo.select("pull_request", &with_unregistered, "").0, repo.every_check());
  repo.back_to_base();
  repo.write("crates/quint-lean/tests/fixtures/small.qnt", "module small {}\n");
  repo.commit();
  repo.assert_full(unknown);
  repo.back_to_base();
  repo.git(&["mv", "models/tooling/gate.qnt", "models/tooling/gate_renamed.qnt"]);
  repo.commit();
  repo.assert_full(unknown);
}

#[test]
fn imports_that_cannot_be_followed_run_every_check() {
  let repo = Repo::new("imports");
  let types = fs::read_to_string(repo.work().join("models/attractor/types.qnt")).expect("types");
  for (name, broken) in [
    ("cycle", format!("{types}\nmodule back {{ import graph.* from \"./graph\" }}\n")),
    ("itself", format!("{types}\nmodule back {{ import types.* from \"./types\" }}\n")),
    ("missing", format!("{types}\nmodule back {{ import absent.* from \"./absent\" }}\n")),
    ("outside", format!("{types}\nmodule back {{ import absent.* from \"../../../../absent\" }}\n")),
    ("no path", format!("{types}\nmodule back {{ import absent.* from }}\n")),
    ("open comment", format!("{types}\n/* open")),
  ] {
    repo.write("models/attractor/types.qnt", &broken);
    repo.commit();
    let (calls, printed) = repo.select("pull_request", &repo.base, "");
    assert_eq!(calls, repo.every_check(), "{name}");
    assert!(printed.contains(FULL), "{name}: {printed}");
    repo.back_to_base();
  }
  // モデルが変わっていなくても、読めない import があれば全件を流す。
  repo.write("models/attractor/types.qnt", &format!("{types}\nmodule back {{ import graph.* from \"./graph\" }}\n"));
  repo.commit();
  let base = repo.git(&["rev-parse", "HEAD"]);
  repo.touch("docs/note.md");
  repo.commit();
  let (calls, printed) = repo.select("pull_request", &base, "");
  assert_eq!(calls, repo.every_check());
  assert!(printed.contains("import を読めないか、循環している"), "{printed}");
}

#[test]
fn a_failing_selected_check_fails_the_command() {
  let repo = Repo::new("failure");
  repo.touch("models/tooling/gate.qnt");
  repo.commit();
  let args = ["verify-model", "--changed", "pull_request", &repo.base, ""];
  let (failed, calls, _) = repo.run(&args, &[("STUB_QUINT_EXIT", "1")]);
  assert_eq!(failed.status.code(), Some(1));
  assert_eq!(calls.lines().count(), 1, "{calls}");
}

#[test]
fn malformed_arguments_are_rejected() {
  let repo = Repo::new("usage");
  for args in [
    &["verify-model", "--changed"][..],
    &["verify-model", "--changed", "pull_request", "a"],
    &["verify-model", "--all", "pull_request", "a", "b"],
    &["verify-model", "models/tooling/gate.qnt"],
    &["quint-changes"],
    &["quint-changes", "pull_request", "a"],
  ] {
    let (output, calls, _) = repo.run(args, &[]);
    assert_eq!(output.status.code(), Some(2), "{args:?}");
    assert!(calls.is_empty(), "{args:?}");
  }
}

#[test]
fn every_model_file_is_reached_by_a_check() {
  let repo = Repo::new("registered");
  let listed = repo.git(&["ls-files", "models/*.qnt"]);
  assert!(listed.lines().count() >= 22, "{listed}");
  for model in listed.lines() {
    repo.touch(model);
    repo.commit();
    let (calls, printed) = repo.select("pull_request", &repo.base, "");
    assert!(!calls.is_empty() && !printed.contains(FULL), "{model} has no check: {printed}");
    repo.back_to_base();
  }
}

/// The steps of the job `Quint models`, each as its own text.
fn quint_steps(ci: &str) -> Vec<String> {
  let start = ci.find("\n  quint:\n").expect("job quint");
  let end = ci.find("\n  veil:\n").expect("job veil");
  ci[start..end].split("\n      - ").skip(1).map(str::to_owned).collect()
}

fn step<'a>(steps: &'a [String], id: &str) -> Result<&'a str, String> {
  let line = format!("\n        id: {id}\n");
  steps.iter().find(|step| step.contains(&line)).map(String::as_str).ok_or_else(|| format!("no step {id}"))
}

fn check_wiring(ci: &str) -> Result<(), String> {
  let steps = quint_steps(ci);
  let bases = r#""$EVENT_NAME" "$PR_BASE" "$MERGE_GROUP_BASE""#;
  for (id, command) in [
    ("check_model", "run: mise run check-model".to_owned()),
    ("verify_model", format!("run: mise exec -- cargo xtask verify-model --changed {bases}")),
    ("check_reserved", "run: cargo xtask check-qnt-reserved".to_owned()),
    ("check_mutants", "run: mise run check-mutant-definitions".to_owned()),
    ("changes", format!("run: cargo xtask quint-changes {bases}")),
  ] {
    let step = step(&steps, id)?;
    if !step.lines().any(|line| line.trim() == command) {
      return Err(format!("{id} must run `{command}`"));
    }
    if step.contains("\n        if:") || step.contains("continue-on-error") {
      return Err(format!("{id} must run every time and must be able to fail the job"));
    }
  }
  for value in [
    "EVENT_NAME: ${{ github.event_name }}",
    "PR_BASE: ${{ github.event.pull_request.base.sha }}",
    "MERGE_GROUP_BASE: ${{ github.event.merge_group.base_sha }}",
  ] {
    if !step(&steps, "changes")?.contains(value) {
      return Err(format!("changes must read {value}"));
    }
  }
  if !step(&steps, "verify_model")?.contains("env: *quint_bases") {
    return Err("verify_model must read the bases of changes".to_owned());
  }
  let only_changed = "if: steps.changes.outputs.changed == 'true'";
  if !step(&steps, "apalache_cache")?.contains(only_changed) {
    return Err("the Apalache cache must be restored only when a check runs".to_owned());
  }
  let gate = step(&steps, "quint_gate")?;
  if !gate.contains("if: ${{ always() && !cancelled() }}") {
    return Err("quint_gate must always run".to_owned());
  }
  for (name, id) in GATE_INPUTS {
    if !gate.contains(&format!("{name}: ${{{{ steps.{id}.outcome }}}}")) {
      return Err(format!("quint_gate must read the outcome of {id}"));
    }
  }
  let script = gate.split_once("run: |\n").ok_or("quint_gate has no script")?.1;
  let passes = |outcomes: [&str; 4]| {
    let env = GATE_INPUTS.iter().map(|(name, _)| *name).zip(outcomes);
    Command::new("bash").args(["-eo", "pipefail", "-c", script]).envs(env).output().expect("bash runs").status.success()
  };
  if !passes(["success"; 4]) {
    return Err("quint_gate must pass when every step succeeds".to_owned());
  }
  for index in 0..4 {
    for outcome in ["failure", "skipped", "cancelled", ""] {
      let mut outcomes = ["success"; 4];
      outcomes[index] = outcome;
      if passes(outcomes) {
        return Err(format!("quint_gate accepts {}={outcome:?}", GATE_INPUTS[index].0));
      }
    }
  }
  Ok(())
}

const GATE_INPUTS: [(&str, &str); 4] = [
  ("TYPECHECK_OUTCOME", "check_model"),
  ("VERIFY_OUTCOME", "verify_model"),
  ("RESERVED_OUTCOME", "check_reserved"),
  ("MUTANTS_OUTCOME", "check_mutants"),
];

#[test]
fn the_quint_job_runs_every_required_step_and_one_break_is_caught() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).expect("ci.yml");
  check_wiring(&ci).expect("ci.yml is wired");
  let run = |id: &str| format!("        id: {id}\n");
  let mut breaks = vec![
    ("run: mise run check-model\n".to_owned(), "run: 'true'\n".to_owned()),
    ("cargo xtask verify-model --changed".to_owned(), "cargo xtask verify-model --skip".to_owned()),
    ("run: cargo xtask check-qnt-reserved\n".to_owned(), "run: 'true'\n".to_owned()),
    ("run: mise run check-mutant-definitions\n".to_owned(), "run: 'true'\n".to_owned()),
    ("env: *quint_bases\n".to_owned(), "env: {}\n".to_owned()),
    ("$TYPECHECK_OUTCOME\" == success".to_owned(), "$TYPECHECK_OUTCOME\" != failure".to_owned()),
    ("$VERIFY_OUTCOME\" == success".to_owned(), "$VERIFY_OUTCOME\" != failure".to_owned()),
    ("$RESERVED_OUTCOME\" == success".to_owned(), "$RESERVED_OUTCOME\" != failure".to_owned()),
    ("$MUTANTS_OUTCOME\" == success".to_owned(), "$MUTANTS_OUTCOME\" != failure".to_owned()),
    (
      "id: quint_gate\n        if: ${{ always() && !cancelled() }}".to_owned(),
      "id: quint_gate\n        if: ${{ success() }}".to_owned(),
    ),
  ];
  for id in ["check_model", "verify_model", "check_reserved", "check_mutants"] {
    let conditional = format!("{}        if: steps.changes.outputs.changed == 'true'\n", run(id));
    breaks.push((run(id), conditional));
    breaks.push((run(id), format!("{}        continue-on-error: true\n", run(id))));
  }
  for (from, to) in breaks {
    assert_eq!(ci.matches(&from).count(), 1, "{from:?} must appear once");
    assert!(check_wiring(&ci.replace(&from, &to)).is_err(), "accepted {to:?}");
  }
}
