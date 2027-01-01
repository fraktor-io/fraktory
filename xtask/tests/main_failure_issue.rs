//! Integration tests of `cargo xtask main-failure-issue`. This file covers `check-registry`, on this repository and on
//! temporary ones, and `main_failure_issue/sync.rs` the handling of a run, on a stub of `gh`.

mod common;
#[path = "main_failure_issue/sync.rs"]
mod sync;

use std::{
  env, fs,
  path::{Path, PathBuf},
  process::{Command, Output},
  sync::atomic::{AtomicUsize, Ordering},
};

const REGISTRY: &str = ".github/main-failure-workflows.toml";

/// Lists `ci.yml` and `deny.yml` as monitored, and `sweep.yml` and the subscriber as ignored.
const VALID_REGISTRY: &str = r#"
[[monitored]]
file = "ci.yml"
workflow = "CI"

[[monitored]]
file = "deny.yml"
workflow = "Dependencies"

[[ignored]]
file = "sweep.yml"
reason = "merge_group only"

[[ignored]]
file = "main-failure-issue.yml"
reason = "the subscriber"
"#;

const SUBSCRIBER: &str = "name: Subscriber\non:\n  workflow_run:\n    workflows:\n      - CI\n      \
                          - Dependencies\n    types: [completed]\n  workflow_dispatch:\n";

fn repository() -> &'static Path {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("xtask is in the repository")
}

/// A temporary root. `new` adds `VALID_REGISTRY` and a valid file for each entry.
struct Sandbox(PathBuf);

impl Drop for Sandbox {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.0);
  }
}

impl Sandbox {
  fn empty() -> Self {
    static COUNTER: AtomicUsize = AtomicUsize::new(0);
    let sequence = COUNTER.fetch_add(1, Ordering::Relaxed);
    let root = env::temp_dir().join(format!("xtask-main-failure-issue-{}-{sequence}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(&root).expect("mkdir");
    Self(root)
  }

  fn new() -> Self {
    let sandbox = Self::empty();
    fs::create_dir_all(sandbox.0.join(".github/workflows")).expect("mkdir");
    sandbox
      .registry(VALID_REGISTRY)
      .workflow("ci.yml", "name: CI")
      .workflow("deny.yml", "name: Dependencies")
      .workflow("sweep.yml", "name: Merge Group Sweep")
      .subscriber(SUBSCRIBER)
  }

  fn subscriber(self, yaml: &str) -> Self {
    fs::write(self.0.join(".github/workflows/main-failure-issue.yml"), yaml).expect("write the subscriber");
    self
  }

  fn registry(self, text: &str) -> Self {
    fs::write(self.0.join(REGISTRY), text).expect("write the registry");
    self
  }

  /// Writes a workflow file whose first lines are `head`.
  fn workflow(self, file: &str, head: &str) -> Self {
    let text = format!("{head}\non:\n  push:\njobs:\n  check:\n    name: Rust checks\n");
    fs::write(self.0.join(".github/workflows").join(file), text).expect("write a workflow");
    self
  }

  fn check(&self) -> Output {
    check_registry(&self.0)
  }

  /// Checks that the command fails and names every one of `causes`.
  fn assert_rejected(&self, causes: &[&str]) {
    let output = self.check();
    let stderr = stderr(&output);
    assert_eq!(output.status.code(), Some(1), "expected {causes:?}: {stderr}");
    for cause in causes {
      assert!(stderr.contains(cause), "expected {cause:?}: {stderr}");
    }
  }
}

fn check_registry(root: &Path) -> Output {
  Command::new(env!("CARGO_BIN_EXE_xtask"))
    .args(["main-failure-issue", "check-registry", "--root"])
    .arg(root)
    .output()
    .expect("xtask runs")
}

fn stderr(output: &Output) -> String {
  String::from_utf8_lossy(&output.stderr).into_owned()
}

fn assert_accepted(output: &Output, count: usize) {
  assert!(output.status.success(), "{}", stderr(output));
  let stdout = String::from_utf8_lossy(&output.stdout);
  assert!(stdout.contains(&format!("({count} workflows verified)")), "{stdout}");
}

#[test]
fn the_registry_of_this_repository_covers_every_workflow() {
  let files = fs::read_dir(repository().join(".github/workflows"))
    .expect("workflows")
    .map(|entry| entry.expect("entry").path())
    .filter(|path| path.extension().is_some_and(|extension| extension == "yml" || extension == "yaml"))
    .count();
  assert_accepted(&check_registry(repository()), files);
}

/// The first line that gives a `ref`. It reads lines, not YAML: an escaped, tagged, anchored or `? ref` key is not found.
fn line_with_ref(yaml: &str) -> Option<&str> {
  yaml.lines().filter(|line| !line.trim_start().starts_with('#')).find(|line| {
    let line = line.replace([' ', '\t', '\'', '"'], "").to_ascii_lowercase();
    line.starts_with("ref:") || line.contains("{ref:") || line.contains(",ref:")
  })
}

fn workflow_of_this_repository(file: &str) -> String {
  fs::read_to_string(repository().join(".github/workflows").join(file)).expect("read the workflow")
}

#[test]
fn monitored_workflows_check_out_the_commit_of_the_run() {
  let registry = fs::read_to_string(repository().join(REGISTRY)).expect("read the registry");
  let registry: toml_edit::DocumentMut = registry.parse().expect("TOML");
  let monitored = registry["monitored"].as_array_of_tables().expect("monitored");
  assert!(!monitored.is_empty(), "no workflow is monitored");
  for entry in monitored {
    let file = entry["file"].as_str().expect("file");
    assert_eq!(
      line_with_ref(&workflow_of_this_repository(file)),
      None,
      "{file}: a monitored workflow must not give `ref:`. The issue records `workflow_run.head_sha`, so the run must \
       check out the commit that started it, and a `ref:` makes it check another one"
    );
  }
}

#[test]
fn a_line_that_gives_a_ref_is_found() {
  let subscriber = workflow_of_this_repository("main-failure-issue.yml");
  assert_eq!(line_with_ref(&subscriber).map(str::trim), Some("ref: main"), "the subscriber runs the code of main");
  for line in [
    "ref: main",
    "ref : main",
    "ref\t: main",
    "'ref': main",
    "\"ref\": main",
    "REF: main",
    "with: {ref: main}",
    "with: {path: x:'a, ref: main, sparse-checkout: b'c}",
  ] {
    let yaml = format!("steps:\n  {line}\n");
    assert_eq!(line_with_ref(&yaml).map(str::trim), Some(line));
  }
}

#[test]
fn a_line_that_only_mentions_a_ref_is_not_found() {
  for line in [
    "scan-ref: .",
    "# ref: main",
    "# with: {ref: main}",
    "path: ${{ github.ref }} # ref: main",
    "save-if: ${{ github.ref == 'refs/heads/main' }}",
  ] {
    assert_eq!(line_with_ref(&format!("steps:\n  {line}\n")), None);
  }
}

#[test]
fn a_file_that_is_not_a_workflow_is_not_counted() {
  let sandbox = Sandbox::new();
  for file in ["README.md", "ci.yml.bak"] {
    fs::write(sandbox.0.join(".github/workflows").join(file), "not a workflow").expect("write a file");
  }
  assert_accepted(&sandbox.check(), 4);
}

#[test]
fn a_workflow_in_neither_list_is_rejected() {
  for file in ["new.yml", "new.yaml"] {
    Sandbox::new().workflow(file, "name: New").assert_rejected(&[file, "monitored にも ignored にも"]);
  }
}

#[test]
fn a_file_listed_twice_is_rejected() {
  let monitored = "[[monitored]]\nfile = \"ci.yml\"\nworkflow = \"CI\"\n";
  let ignored = "[[ignored]]\nfile = \"ci.yml\"\nreason = \"again\"\n";
  for entry in [monitored, ignored] {
    Sandbox::new().registry(&format!("{VALID_REGISTRY}\n{entry}")).assert_rejected(&["`ci.yml`", "重複して載って"]);
  }
}

#[test]
fn an_ignored_workflow_without_a_reason_is_rejected() {
  for reason in ["", "reason = \"\"", "reason = \"  \""] {
    let registry = VALID_REGISTRY.replace("reason = \"merge_group only\"", reason);
    Sandbox::new().registry(&registry).assert_rejected(&["`sweep.yml`", "理由（reason）がありません"]);
  }
}

#[test]
fn a_listed_file_that_does_not_exist_is_rejected() {
  let monitored = "[[monitored]]\nfile = \"gone.yml\"\nworkflow = \"Gone\"\n";
  let ignored = "[[ignored]]\nfile = \"gone.yml\"\nreason = \"gone\"\n";
  for entry in [monitored, ignored] {
    Sandbox::new().registry(&format!("{VALID_REGISTRY}\n{entry}")).assert_rejected(&["`gone.yml`", "存在しません"]);
  }
}

#[test]
fn a_malformed_registry_is_rejected() {
  for (from, to, cause) in [
    ("[[ignored]]", "[[ignore]]", "未知のキー `ignore`"),
    ("reason =", "reasons =", "未知のキー `reasons`"),
    ("reason = \"merge_group only\"", "reason = 1", "`reason` は文字列"),
    ("file = \"ci.yml\"\n", "", "file がありません"),
    ("workflow = \"CI\"\n", "", "workflow がありません"),
    ("workflow = \"CI\"", "workflow = CI", "構文エラー"),
  ] {
    Sandbox::new().registry(&VALID_REGISTRY.replacen(from, to, 1)).assert_rejected(&[cause]);
  }
  Sandbox::new().registry("[ignored]").assert_rejected(&["[[ignored]] で書いて"]);
}

#[test]
fn a_monitored_name_that_differs_from_the_file_is_rejected() {
  for head in ["name: CI 2", "name: ci", "name: \"CI \""] {
    Sandbox::new().workflow("ci.yml", head).assert_rejected(&["`ci.yml`", "workflow `CI`", "一致しません"]);
  }
}

#[test]
fn an_ignored_workflow_with_the_name_of_a_monitored_one_is_rejected() {
  for head in ["name: CI", "name: 'CI' # sweep", "name: \"\\x43I\""] {
    Sandbox::new().workflow("sweep.yml", head).assert_rejected(&["`ci.yml`", "`sweep.yml`", "どちらも `CI`"]);
  }
}

#[test]
fn two_monitored_workflows_with_the_same_name_are_rejected() {
  Sandbox::new()
    .registry(&VALID_REGISTRY.replace("workflow = \"Dependencies\"", "workflow = \"CI\""))
    .workflow("deny.yml", "name: \"CI\"")
    .assert_rejected(&["`ci.yml`", "`deny.yml`", "どちらも `CI`"]);
}

#[test]
fn ignored_workflows_may_share_a_name() {
  let entry = "[[ignored]]\nfile = \"sweep2.yaml\"\nreason = \"manual only\"\n";
  let sandbox =
    Sandbox::new().registry(&format!("{VALID_REGISTRY}\n{entry}")).workflow("sweep2.yaml", "name: Merge Group Sweep");
  assert_accepted(&sandbox.check(), 5);
}

/// Reads each form in a monitored file, where the name must equal the one of the registry, and in an ignored file, where
/// it must collide with the same monitored name.
#[test]
fn a_name_is_read_as_yaml_reads_it() {
  for (head, name) in [
    ("name: CI", "CI"),
    ("name:   CI  ", "CI"),
    ("name: CI # note", "CI"),
    ("name: CI#1", "CI#1"),
    ("name: CI:nightly", "CI:nightly"),
    ("name: 失敗の通知", "失敗の通知"),
    ("name: 3rd party # note", "3rd party"),
    ("name: 🚀 Deploy", "🚀 Deploy"),
    ("name: 1.0.0", "1.0.0"),
    ("name: 0xCI", "0xCI"),
    ("name: -CI", "-CI"),
    ("name: True story", "True story"),
    ("name: Infinity", "Infinity"),
    ("name: \"CI\"", "CI"),
    ("name: \"CI\" # note", "CI"),
    ("name: \"CI # 1\"", "CI # 1"),
    ("name: 'Cargo Deny' # comment", "Cargo Deny"),
    ("name: 'Owner''s CI'", "Owner's CI"),
    (r#"name: "a \"b\" \\ \/ c\ d""#, r#"a "b" \ / c d"#),
    (r#"name: "\x43\u0049 \U0001F680""#, "CI 🚀"),
    ("name: \"1.0\"", "1.0"),
    ("name: 'null'", "null"),
    ("# header\n\nname: CI\n\n  # indented comment\n", "CI"),
    ("\u{FEFF}name: CI", "CI"),
    ("name: CI\r\nenv:\r\n  A: 1\r", "CI"),
  ] {
    let plain = format!("name: '{}'", name.replace('\'', "''"));
    let registry = VALID_REGISTRY.replacen("workflow = \"CI\"", &format!("workflow = '''{name}'''"), 1);

    let subscriber = SUBSCRIBER.replace("CI", plain.trim_start_matches("name: "));
    let monitored = Sandbox::new().registry(&registry).workflow("ci.yml", head).subscriber(&subscriber).check();
    assert!(monitored.status.success(), "{head:?}: {}", stderr(&monitored));

    Sandbox::new()
      .registry(&registry)
      .workflow("ci.yml", &plain)
      .workflow("sweep.yml", head)
      .assert_rejected(&["`sweep.yml`", &format!("どちらも `{name}`")]);
  }
}

#[test]
fn a_name_that_cannot_be_read_for_certain_is_rejected_in_either_list() {
  let not_first = "最初のキーは `name:` に";
  let duplicate = "`name:` が重複しています";
  let empty = "`name:` の値が空です";
  let unquoted = "引用符で囲んで";
  let unclosed = "引用符が閉じていません";
  let escape = "対応していないエスケープ";
  let trailing = "余分な文字";
  let continued = "次の行に続いています";
  let key = "`<キー>:` の形で書いてください";
  let indented = "最初のキーが字下げされています";
  let control = "`name:` の値に制御文字";
  let character = "使えない文字";
  let cases = [
    ("", not_first),
    ("# name: CI", not_first),
    ("  name: CI", indented),
    ("  name: CI\nname: Sweep", indented),
    ("run-name: Other\nname: CI", not_first),
    ("run-name: \"start\nname: CI\nx: end\"", not_first),
    ("run-name: 'start\nname: CI\nx: end'", not_first),
    ("env: {A: 1,\nname: CI}", not_first),
    ("on: [push,\nname: CI]", not_first),
    ("env:\n  A: \"unclosed\nname: CI", not_first),
    ("name: CI\nrun-name: \"start\nname: Other\nx: end\"", duplicate),
    ("name: CI\nname: CI", duplicate),
    ("name: CI\nenv:\n  A: 1\nname: Other", duplicate),
    ("\u{FEFF}name: CI\nname: Sweep", duplicate),
    ("name:CI", key),
    ("name:#CI", key),
    ("name:\tCI", key),
    ("name : CI", key),
    ("\"name\": CI", key),
    ("name: Sweep\n'name': CI", key),
    ("name: Sweep\n\"na\\u006de\": CI", key),
    ("name: Sweep\n? name\n: CI", key),
    ("name: Sweep\nname # broken", key),
    ("name: Sweep\n!!str name: CI", key),
    ("name: Sweep\n&a name: CI", key),
    ("name: Sweep\n<<: {name: CI}", key),
    ("{name: CI}", key),
    ("---\nname: CI", key),
    ("name: Sweep\n...\n", key),
    ("name: Sweep\n--- {name: CI}", key),
    ("%YAML 1.2\nname: CI", key),
    ("name: Sweep\n- CI", key),
    ("name: Sweep\n# note\rname: CI", character),
    ("name: CI\rname: Other", character),
    ("name: CI\r\r\nenv:", character),
    ("name: Sweep\n# note\u{85}name: CI", character),
    ("name: Sweep\n# note\u{2028}name: CI", character),
    ("name: Sweep\n# note\u{2029}name: CI", character),
    ("\u{FEFF}\u{FEFF}name: CI", character),
    ("name: Sweep\n\u{FEFF}name: CI", character),
    ("name: \"C\0I\"", character),
    ("name:", empty),
    ("name:   ", empty),
    ("name: # CI", empty),
    ("name: \"\"", empty),
    ("name: ''", empty),
    ("name: ' ' # CI", empty),
    ("name:\n  CI", empty),
    ("name: |", unquoted),
    ("name: |-\n  CI", unquoted),
    ("name: >", unquoted),
    ("name: >-\n  CI", unquoted),
    ("name: >+ # note\n  CI", unquoted),
    ("name: &ci CI", unquoted),
    ("name: *ci", unquoted),
    ("name: !!str CI", unquoted),
    ("name: [CI]", unquoted),
    ("name: {CI: 1}", unquoted),
    ("name: ]CI", unquoted),
    ("name: }CI", unquoted),
    ("name: ,CI", unquoted),
    ("name: %CI", unquoted),
    ("name: @CI", unquoted),
    ("name: `CI`", unquoted),
    ("name: - CI", unquoted),
    ("name: -", unquoted),
    ("name: ? CI", unquoted),
    ("name: : CI", unquoted),
    ("name: ~", unquoted),
    ("name: null", unquoted),
    ("name: NULL # note", unquoted),
    ("name: true", unquoted),
    ("name: False", unquoted),
    ("name: yes", unquoted),
    ("name: No", unquoted),
    ("name: on", unquoted),
    ("name: OFF", unquoted),
    ("name: 42", unquoted),
    ("name: -42", unquoted),
    ("name: 1_000", unquoted),
    ("name: 1.0", unquoted),
    ("name: .5", unquoted),
    ("name: 1e5", unquoted),
    ("name: +1.5E-3", unquoted),
    ("name: 0x10", unquoted),
    ("name: 0o17", unquoted),
    ("name: .inf", unquoted),
    ("name: -.INF", unquoted),
    ("name: .NaN", unquoted),
    ("name: CI: nightly", unquoted),
    ("name: CI:", unquoted),
    ("name: \"CI", unclosed),
    ("name: 'CI", unclosed),
    ("name: 'CI''", unclosed),
    ("name: \"CI\\\"", unclosed),
    ("name: \"CI\\", unclosed),
    ("name: \"CI\n  nightly\"", unclosed),
    ("name: \"C\\q\"", escape),
    ("name: \"CI\\0X\"", escape),
    ("name: \"CI\\nX\"", escape),
    ("name: \"CI\\rX\"", escape),
    ("name: \"CI\\tX\"", escape),
    ("name: \"\\x4\"", escape),
    ("name: \"\\x+4\"", escape),
    ("name: \"\\uD83D\\uDE00\"", escape),
    ("name: \"\\u00あ\"", escape),
    ("name: \"CI\\x00X\"", control),
    ("name: \"CI\\x0AX\"", control),
    ("name: \"CI\\u000DX\"", control),
    ("name: \"CI\\U00000009X\"", control),
    ("name: \"CI\\x7FX\"", control),
    ("name: \"CI\\u0085X\"", control),
    ("name: CI\tX", control),
    ("name: 'CI\tX'", control),
    ("name: \"CI\" nightly", trailing),
    ("name: 'CI' nightly", trailing),
    ("name: \"CI\"# note", trailing),
    ("name: 'CI'\"\"", trailing),
    ("name: CI\n  nightly", continued),
    ("name: CI\n\n\tnightly", continued),
    ("name: \"CI\" # note\n  # note\n  nightly", continued),
  ];
  // Each case runs the command in a root of its own, so the two lists run side by side.
  std::thread::scope(|scope| {
    for file in ["ci.yml", "sweep.yml"] {
      scope.spawn(move || {
        for (head, cause) in cases {
          let output = Sandbox::new().workflow(file, head).check();
          let stderr = stderr(&output);
          assert_eq!(output.status.code(), Some(1), "{file} {head:?}: {stderr}");
          assert!(stderr.contains(file) && stderr.contains(cause), "{file} {head:?}, expected {cause:?}: {stderr}");
        }
      });
    }
  });
}

#[test]
fn the_subscriptions_are_read_as_yaml_reads_them() {
  let yaml = "# note\nname: 'Subscriber'\n\non: # note\n # note\n workflow_run:\n   workflows: # note\n    \
              - 'Dependencies' # note\n\n # note\n    - \"CI\"\n   branches: [main]\n push:\njobs:\n";
  let marked =
    [format!("\u{FEFF}# header\n{SUBSCRIBER}"), format!("\u{FEFF}\n{SUBSCRIBER}"), format!("\u{FEFF}{SUBSCRIBER}")];
  for yaml in marked.iter().map(String::as_str).chain([yaml]) {
    assert_accepted(&Sandbox::new().subscriber(yaml).check(), 4);
  }
}

#[test]
fn subscriptions_that_differ_from_the_monitored_workflows_are_rejected() {
  let (shape, block, order) = ("`- <名前>` の形", "字下げしたブロックで", "この順で書いてください");
  for (from, to, cause) in [
    ("      - CI\n", "", "[\"Dependencies\"] が"),
    ("      - CI\n", "      - CI\n      - Sweep\n", "[\"CI\", \"Dependencies\", \"Sweep\"] が"),
    ("      - CI\n", "      - CI\n      - 'CI' # again\n", "[\"CI\", \"CI\", \"Dependencies\"] が"),
    ("- CI", "- # CI", "の値が空です"),
    ("- CI", "-", shape),
    ("      - CI", "       - CI", shape),
    ("- CI", "- [CI]", "引用符で囲んで"),
    ("      - CI\n      - Dependencies\n", "", block),
    ("    workflows:", "    workflows: [CI]", block),
    ("  workflow_run:", "  workflow_run: {}", block),
    ("on:", "on: push", block),
    // In the first three of these, the last block alone would match the registry, and in the others the first one.
    ("    workflows:", "    workflows:\n      - CI\n    workflows:", block),
    ("  workflow_run:", "  workflow_run:\n    workflows:\n      - CI\n  workflow_run:", block),
    ("on:", "on:\n  workflow_run:\n    workflows:\n      - CI\non:", block),
    ("    types:", "    workflows:", block),
    ("  workflow_dispatch:", "  workflow_run:", block),
    ("  workflow_dispatch:", "on:", block),
    ("    workflows:\n      - CI\n      - Dependencies\n", "", order),
    ("    workflows:", "    types: []\n    workflows:", order),
    ("    workflows:", "      types: []\n    workflows:", order),
    ("  workflow_run:", "  push:\n  workflow_run:", order),
    ("on:", "run-name: Run\non:", order),
    ("    workflows:", "    \"workflows\":", "`<キー>:` の形"),
    ("    types:", "   types:", "字下げがそろっていません"),
  ] {
    Sandbox::new().subscriber(&SUBSCRIBER.replacen(from, to, 1)).assert_rejected(&["main-failure-issue.yml", cause]);
  }
  Sandbox::new().workflow("main-failure-issue.yml", "name: Subscriber").assert_rejected(&[order, "`  push:`"]);
  let sandbox = Sandbox::new().subscriber("name: Subscriber");
  sandbox.assert_rejected(&["main-failure-issue.yml", "`on:` は 1 回だけ"]);
  fs::remove_file(sandbox.0.join(".github/workflows/main-failure-issue.yml")).expect("remove the subscriber");
  sandbox.assert_rejected(&["main-failure-issue.yml", "存在しません"]);
}

/// The only event is `workflow_dispatch`. Its description holds what looks like the subscriptions.
#[test]
fn subscriptions_inside_the_description_of_an_input_are_rejected() {
  let yaml = "name: Subscriber\non:\n  workflow_dispatch:\n    inputs:\n      note:\n        type: string\n        \
              description: \"example\n  workflow_run:\n    workflows:\n      - CI\n      - Dependencies\n    \
              types: [completed]\n    branches: [main]\n  workflow_dispatch: end\"\n";
  Sandbox::new().subscriber(yaml).assert_rejected(&["main-failure-issue.yml", "この順で", "`  workflow_dispatch:`"]);
}

#[test]
fn an_unreadable_root_is_rejected() {
  let without_registry = Sandbox::new();
  fs::remove_file(without_registry.0.join(REGISTRY)).expect("remove the registry");
  without_registry.assert_rejected(&["main-failure-workflows.toml", "読めません"]);

  let without_workflows = Sandbox::new();
  for file in ["ci.yml", "deny.yml", "sweep.yml", "main-failure-issue.yml"] {
    fs::remove_file(without_workflows.0.join(".github/workflows").join(file)).expect("remove a workflow");
  }
  without_workflows.assert_rejected(&["ワークフローのファイルがありません"]);
  fs::write(without_workflows.0.join(".github/workflows/ci.yml"), "# name: CI\n").expect("write a workflow");
  without_workflows.assert_rejected(&["ci.yml", "`name:` がありません"]);
}

#[test]
fn unknown_arguments_are_a_usage_error() {
  for args in ["", "sync --run-id 1", "verify --force", "check-registry --root", "check-registry --other ."] {
    let args: Vec<&str> = args.split_whitespace().collect();
    let output =
      Command::new(env!("CARGO_BIN_EXE_xtask")).arg("main-failure-issue").args(&args).output().expect("xtask runs");
    assert_eq!(output.status.code(), Some(2), "{args:?}: {}", stderr(&output));
  }
}

/// The step has no condition of its own, so it runs whenever `Rust checks` does, and before the tests whose outcome
/// `Fraktory CI Gate` reads.
#[test]
fn ci_runs_the_check_in_the_required_job() {
  let ci = fs::read_to_string(repository().join(".github/workflows/ci.yml")).expect("read ci.yml");
  let job = &ci[ci.find("\n  check:\n").expect("check job")..ci.find("\n  quint:\n").expect("quint job")];
  let at = job.find("- name: Main failure workflow registry\n").expect("step");
  assert!(at < job.find("id: workspace_tests").expect("workspace tests"));
  let step = job[at..].split("\n      - ").next().expect("step");
  assert!(step.contains("run: cargo xtask main-failure-issue check-registry"), "{step}");
  assert!(!step.contains("if:") && !step.contains("continue-on-error"), "{step}");
}
