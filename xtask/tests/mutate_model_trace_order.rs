//! Integration tests and negative controls for `cargo xtask check-mutant-trace-order`.
//!
//! Uses a temporary repository with stubbed `cargo`, `quint`, and a fake MBT test binary that invokes the real
//! `quint` shim placed at the front of `PATH` by `xtask`.

use std::{
  env, fs,
  os::unix::fs::PermissionsExt,
  path::PathBuf,
  process::{Command, Output},
};

const REAL_QUINT_STUB: &str = r#"#!/bin/sh
cmd=$1; shift
case "$cmd" in
  typecheck)
    grep -q "TYPECHECK-FAIL" "$1" && { echo "[error] typecheck failed"; exit 1; }
    exit 0 ;;
  run)
    out=; n=; spec=
    while [ $# -gt 0 ]; do
      case "$1" in
        --out-itf) out=$2; shift 2 ;;
        --out-itf=*) out=${1#--out-itf=}; shift ;;
        --n-traces) n=$2; shift 2 ;;
        --n-traces=*) n=${1#--n-traces=}; shift ;;
        --*) shift 2 ;;
        *) spec=$1; shift ;;
      esac
    done
    if grep -q "QUINT-FAIL" "$spec"; then
      echo "real quint failed" >&2
      exit 1
    fi
    if grep -q "QUINT-SHORT-COUNT" "$spec"; then
      f0=$(printf '%s' "$out" | sed 's/{seq}/0/')
      printf '{"behavior":"PASS"}\n' >"$f0"
      exit 0
    fi
    line=$(sed -n 's/^TRACES //p' "$spec" | head -1)
    i=0
    for beh in $line; do
      f=$(printf '%s' "$out" | sed "s/{seq}/$i/")
      printf '{"behavior":"%s"}\n' "$beh" >"$f"
      i=$((i + 1))
    done
    exit 0 ;;
  *) echo "unknown quint cmd: $cmd" >&2; exit 2 ;;
esac
"#;

const FAKE_TEST_BIN: &str = r#"#!/bin/sh
for arg in "$@"; do
  if [ "$arg" = "--list" ]; then
    for a2 in "$@"; do
      if [ "$a2" = "--ignored" ]; then
        echo "sample_mbt_random: test"
        exit 0
      fi
    done
    echo "sample_mbt: test"
    echo "sample_mbt_random: test"
    exit 0
  fi
done

spec="../../models/m.qnt"
if [ -n "${FAKE_SPEC_REL:-}" ]; then
  spec="$FAKE_SPEC_REL"
fi
if grep -q "SKIP-SHIM" "$spec"; then
  printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
  echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
  exit 101
fi

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

if grep -q "MISSING-OUT-ITF" "$spec"; then
  quint run --mbt --n-traces 2 "$spec" || exit 101
elif grep -q "MISSING-N-TRACES" "$spec"; then
  quint run --mbt --out-itf "$tmpdir/trace_{seq}.itf.json" "$spec" || exit 101
else
  quint run --mbt --n-traces 2 --out-itf "$tmpdir/trace_{seq}.itf.json" "$spec" || exit 101
fi

if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "capture" ] && grep -q "CAPTURE-ONLY-EXIT-2" "$spec"; then
  echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
  exit 2
fi

for f in "$tmpdir"/*.itf.json; do
  [ -f "$f" ] || continue
  beh=$(sed -n 's/.*"behavior":"\([^"]*\)".*/\1/p' "$f")
  case "$beh" in
    PASS)
      ;;
    DIV-*)
      rest=${beh#DIV-}
      act=${rest%%-*}
      fld=${rest#*-}
      if [ "${QUINT_VERBOSE:-}" = "1" ]; then
        printf 'Action taken: %s\n' "$act"
      fi
      printf 'Specification and implementation states diverge\n State {\n-    %s: 1,\n+    %s: 2,\n }\n' "$fld" "$fld"
      echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      exit 101 ;;
    ABNORMAL-EXIT-AFTER-DIV)
      printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
      echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "replay" ]; then
        exit 2
      fi
      exit 101 ;;
    SIGNAL-AFTER-DIV)
      printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
      echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "replay" ]; then
        kill -9 $$
      fi
      exit 101 ;;
    TWO-FAILED-AFTER-DIV)
      printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
      if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "replay" ]; then
        echo "test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      else
        echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      fi
      exit 101 ;;
    DUP-SUMMARY-AFTER-DIV)
      printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
      echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "replay" ]; then
        echo "test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      fi
      exit 101 ;;
    STDERR-ONLY-SUMMARY)
      printf 'Action taken: a\nSpecification and implementation states diverge\n State {\n-    f1: 1,\n+    f1: 2,\n }\n'
      if [ "${FRAKTORY_QUINT_SHIM_MODE:-}" = "replay" ]; then
        echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s" >&2
      else
        echo "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
      fi
      exit 101 ;;
  esac
done

echo "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s"
exit 0
"#;

struct StubRepo {
  dir: PathBuf,
}

impl Drop for StubRepo {
  fn drop(&mut self) {
    let _ = fs::remove_dir_all(&self.dir);
  }
}

impl StubRepo {
  fn new(name: &str, spec: &str, def: &str, require_verbose_at_build: bool) -> Self {
    let dir = env::temp_dir().join(format!("xtask-trace-order-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    for sub in ["models", "xtask", "bin", "crates/p/src", "crates/p/tests"] {
      fs::create_dir_all(dir.join(sub)).expect("create stub dirs");
    }
    fs::write(dir.join("crates/p/tests/t.rs"), "").expect("write stub test");
    fs::write(dir.join("models/m.qnt"), spec).expect("write spec");
    fs::write(dir.join("xtask/Cargo.toml"), "").expect("write xtask marker");
    fs::write(dir.join("models/m.mutants.json"), def).expect("write def");

    let fake_test = dir.join("bin/fake_test");
    fs::write(&fake_test, FAKE_TEST_BIN).expect("write fake test");
    fs::set_permissions(&fake_test, fs::Permissions::from_mode(0o755)).expect("chmod fake test");

    let fake_test2 = dir.join("bin/fake_test2");
    fs::write(&fake_test2, FAKE_TEST_BIN.replace("../../models/m.qnt", "../../models/m2.qnt"))
      .expect("write fake test2");
    fs::set_permissions(&fake_test2, fs::Permissions::from_mode(0o755)).expect("chmod fake test2");

    let quint_stub = dir.join("bin/quint");
    fs::write(&quint_stub, REAL_QUINT_STUB).expect("write quint stub");
    fs::set_permissions(&quint_stub, fs::Permissions::from_mode(0o755)).expect("chmod quint stub");

    let verbose_guard = if require_verbose_at_build {
      "if [ \"${QUINT_VERBOSE:-}\" != \"1\" ]; then echo 'missing QUINT_VERBOSE=1' >&2; exit 1; fi\n"
    } else {
      ""
    };
    let cargo_stub = format!(
      "#!/bin/sh\n{verbose_guard}target=t\nwhile [ $# -gt 0 ]; do case \"$1\" in --test) target=$2; shift 2 ;; *) shift ;; esac; done\nexe=\"{}\"\nif [ \"$target\" = \"t2\" ]; then exe=\"{}\"; fi\nprintf '{{\"reason\":\"compiler-artifact\",\"target\":{{\"name\":\"%s\"}},\"executable\":\"%s\"}}\\n' \"$target\" \"$exe\"\n",
      fake_test.display(),
      fake_test2.display()
    );
    let cargo_path = dir.join("bin/cargo");
    fs::write(&cargo_path, cargo_stub).expect("write cargo stub");
    fs::set_permissions(&cargo_path, fs::Permissions::from_mode(0o755)).expect("chmod cargo stub");

    Self { dir }
  }

  fn run(&self, args: &[&str]) -> Output {
    let old_path = env::var_os("PATH").unwrap_or_default();
    let mut paths = vec![self.dir.join("bin")];
    paths.extend(env::split_paths(&old_path));
    let joined = env::join_paths(paths).expect("join PATH");
    Command::new(env!("CARGO_BIN_EXE_xtask"))
      .arg("check-mutant-trace-order")
      .args(args)
      .current_dir(&self.dir)
      .env("PATH", joined)
      .output()
      .expect("run xtask check-mutant-trace-order")
  }

  fn git(&self, args: &[&str]) -> String {
    let out = Command::new("git").args(args).current_dir(&self.dir).output().expect("run git");
    assert!(out.status.success(), "git {args:?} failed: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).trim().to_owned()
  }
}

fn def_json(mutant_to: &str) -> String {
  format!(
    r#"{{
  "spec": "models/m.qnt",
  "test": "t",
  "package": "p",
  "targets": ["crates/p/src"],
  "actions": ["init", "a"],
  "invariants": ["i1"],
  "state_fields": ["f1", "f2"],
  "mutants": [
    {{
      "id": "m1",
      "replace": {{ "from": "TRACES PASS PASS", "to": "{mutant_to}" }},
      "expect": {{ "violated_invariants": ["i1"], "mbt": {{ "action": "a", "item": "f1" }} }}
    }}
  ]
}}"#
  )
}

#[test]
fn passes_when_all_failing_traces_diverge_uniquely_and_unmutated_passes() {
  let repo = StubRepo::new("pass", "TRACES PASS PASS\n", &def_json("TRACES PASS DIV-a-f1"), true);
  let out = repo.run(&["models/m.mutants.json"]);
  assert!(
    out.status.success(),
    "stdout:\n{}\nstderr:\n{}",
    String::from_utf8_lossy(&out.stdout),
    String::from_utf8_lossy(&out.stderr)
  );
  let stdout = String::from_utf8_lossy(&out.stdout);
  assert!(stdout.contains("一意 OK: m1"), "{stdout}");
}

#[test]
fn fails_on_ambiguous_trace_order_dependent_mutant() {
  let repo = StubRepo::new("ambiguous", "TRACES PASS PASS\n", &def_json("TRACES DIV-a-f1 DIV-a-f2"), true);
  let out = repo.run(&["models/m.mutants.json"]);
  assert!(!out.status.success(), "ambiguous mutant must fail");
  let stderr = String::from_utf8_lossy(&out.stderr);
  assert!(stderr.contains("AmbiguousDivergence"), "{stderr}");
  assert!(stderr.contains("a/f2"), "{stderr}");
}

#[test]
fn fails_when_unmutated_model_is_broken() {
  let repo = StubRepo::new("broken-unmutated", "TRACES PASS DIV-a-f1\n", &def_json("TRACES DIV-a-f1 DIV-a-f1"), true);
  let def = def_json("TRACES DIV-a-f1 DIV-a-f1").replace("TRACES PASS PASS", "TRACES PASS DIV-a-f1");
  fs::write(repo.dir.join("models/m.mutants.json"), def).expect("rewrite def");
  let out = repo.run(&["models/m.mutants.json"]);
  assert!(!out.status.success(), "broken unmutated model must fail");
}

#[test]
fn fails_as_unreadable_on_abnormal_exit_signal_wrong_count_duplicate_summary_stderr_summary_or_missing_shim() {
  for (name, to) in [
    ("abnormal-exit", "TRACES PASS ABNORMAL-EXIT-AFTER-DIV"),
    ("signal-kill", "TRACES PASS SIGNAL-AFTER-DIV"),
    ("wrong-test-count", "TRACES PASS TWO-FAILED-AFTER-DIV"),
    ("dup-summary", "TRACES PASS DUP-SUMMARY-AFTER-DIV"),
    ("stderr-summary", "TRACES PASS STDERR-ONLY-SUMMARY"),
    ("missing-shim", "TRACES PASS PASS\\nSKIP-SHIM"),
  ] {
    let repo = StubRepo::new(name, "TRACES PASS PASS\n", &def_json(to), true);
    let out = repo.run(&["models/m.mutants.json"]);
    assert!(!out.status.success(), "{name} must fail");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
      stderr.contains("UnreadableTrace") || stderr.contains("シムが採取モードで1回だけ呼ばれなかった"),
      "{name}: unexpected stderr:\n{stderr}"
    );
  }
}

#[test]
fn fails_when_mutant_capture_exits_abnormally_even_if_replay_would_match() {
  let repo = StubRepo::new(
    "capture-only-exit-2",
    "TRACES PASS PASS\n",
    &def_json("TRACES PASS DIV-a-f1\\nCAPTURE-ONLY-EXIT-2"),
    true,
  );
  let out = repo.run(&["models/m.mutants.json"]);
  assert!(!out.status.success(), "capture-only exit 2 must fail closed");
  let stderr = String::from_utf8_lossy(&out.stderr);
  assert!(stderr.contains("トレース採取の実行健全性検証に失敗した"), "{stderr}");
}

#[test]
fn fails_when_shim_flags_missing_or_capture_count_mismatches_or_real_quint_fails() {
  for (name, to) in [
    ("missing-out-itf", "TRACES PASS DIV-a-f1\\nMISSING-OUT-ITF"),
    ("missing-n-traces", "TRACES PASS DIV-a-f1\\nMISSING-N-TRACES"),
    ("short-count", "TRACES PASS DIV-a-f1\\nQUINT-SHORT-COUNT"),
    ("quint-fail", "TRACES PASS DIV-a-f1\\nQUINT-FAIL"),
  ] {
    let repo = StubRepo::new(name, "TRACES PASS PASS\n", &def_json(to), true);
    let out = repo.run(&["models/m.mutants.json"]);
    assert!(!out.status.success(), "{name} must fail");
  }
}

#[test]
fn merge_group_changes_mode_skips_docs_runs_single_changed_def_and_falls_back_on_missing_base() {
  let repo = StubRepo::new("merge-group-diff", "TRACES PASS PASS\n", &def_json("TRACES PASS DIV-a-f1"), true);
  fs::write(repo.dir.join("models/m2.qnt"), "TRACES PASS PASS\n").expect("write m2.qnt");
  fs::write(repo.dir.join("crates/p/tests/t2.rs"), "").expect("write t2.rs");
  fs::create_dir_all(repo.dir.join("crates/p/src2")).expect("create src2");
  let def2 = def_json("TRACES PASS DIV-a-f1")
    .replace("models/m.qnt", "models/m2.qnt")
    .replace("\"test\": \"t\"", "\"test\": \"t2\"")
    .replace("crates/p/src", "crates/p/src2");
  fs::write(repo.dir.join("models/m2.mutants.json"), def2).expect("write m2.mutants.json");
  fs::write(repo.dir.join("README.md"), "base\n").expect("write README");

  repo.git(&["init", "-q"]);
  repo.git(&["config", "user.email", "test@example.com"]);
  repo.git(&["config", "user.name", "Test"]);
  repo.git(&["add", "-A"]);
  repo.git(&["commit", "-q", "-m", "chore: base"]);
  let base_sha = repo.git(&["rev-parse", "HEAD"]);

  // (a) docs-only change on merge_group -> 0 definitions selected, skips cleanly
  fs::write(repo.dir.join("README.md"), "updated docs\n").expect("update README");
  repo.git(&["add", "README.md"]);
  repo.git(&["commit", "-q", "-m", "docs: update readme"]);
  let out_docs = repo.run(&["--changes", "merge_group", &base_sha]);
  assert!(out_docs.status.success(), "stderr:\n{}", String::from_utf8_lossy(&out_docs.stderr));
  let stdout_docs = String::from_utf8_lossy(&out_docs.stdout);
  assert!(stdout_docs.contains("対象の変異定義なし（スキップ）"), "{stdout_docs}");

  // (b) 1 mutant definition changed on merge_group -> runs ONLY that 1 definition
  let base_after_docs = repo.git(&["rev-parse", "HEAD"]);
  fs::write(repo.dir.join("models/m.qnt"), "TRACES PASS PASS\n// touched\n").expect("touch m.qnt");
  repo.git(&["add", "models/m.qnt"]);
  repo.git(&["commit", "-q", "-m", "chore: touch m.qnt"]);
  let out_one = repo.run(&["--changes", "merge_group", &base_after_docs]);
  assert!(out_one.status.success(), "stderr:\n{}", String::from_utf8_lossy(&out_one.stderr));
  let stdout_one = String::from_utf8_lossy(&out_one.stdout);
  assert!(stdout_one.contains("check-mutant-trace-order: OK models/m.mutants.json"), "{stdout_one}");
  assert!(!stdout_one.contains("models/m2.mutants.json"), "{stdout_one}");
  assert!(stdout_one.contains("全 1 定義が読込順一意"), "{stdout_one}");

  // (c) unknown base on merge_group -> Fail-Closed runs ALL definitions (2 definitions)
  let out_missing_base = repo.run(&["--changes", "merge_group", "0000000000000000000000000000000000000000"]);
  assert!(out_missing_base.status.success(), "stderr:\n{}", String::from_utf8_lossy(&out_missing_base.stderr));
  let stdout_all = String::from_utf8_lossy(&out_missing_base.stdout);
  assert!(stdout_all.contains("全 2 定義が読込順一意"), "{stdout_all}");
}
