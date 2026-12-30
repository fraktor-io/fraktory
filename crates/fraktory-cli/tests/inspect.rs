//! Exercise the installed command interface and compare both streams byte for byte.
use std::{
  env, fs,
  io::Write,
  path::{Path, PathBuf},
  process::{Command, Output},
};

fn demos() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR")).join("../../demos/dot")
}

fn inspect(path: &Path) -> Output {
  Command::new(env!("CARGO_BIN_EXE_fraktory")).arg("inspect").arg(path).output().unwrap()
}

fn check_demo(name: &str, code: i32) -> Output {
  let base = demos().join(name);
  let path = base.with_extension("dot");
  let output = inspect(&path);
  assert_eq!(output.status.code(), Some(code));
  assert_eq!(format!("{code}\n").as_bytes(), fs::read(base.with_extension("exit")).unwrap());
  assert_eq!(output.stdout, fs::read(base.with_extension("stdout")).unwrap());
  assert_eq!(output.stderr, fs::read(base.with_extension("stderr")).unwrap());
  assert_eq!(inspect(&path), output);
  output
}

#[test]
fn three_node() {
  check_demo("three_node", 0);
}

#[test]
fn missing_start() {
  let output = check_demo("missing_start", 1);
  assert!(String::from_utf8(output.stderr).unwrap().contains("start_node"));
}

fn inspect_source(name: &str, source: &str) -> Output {
  let path = env::temp_dir().join(format!("fraktory-{}-{name}.dot", std::process::id()));
  fs::File::create_new(&path).unwrap().write_all(source.as_bytes()).unwrap();
  let output = inspect(&path);
  fs::remove_file(path).unwrap();
  output
}

fn failure(output: Output) -> String {
  assert_eq!(output.status.code(), Some(1));
  assert!(output.stdout.is_empty());
  String::from_utf8(output.stderr).unwrap()
}

#[test]
fn reports_all_pipeline_errors_in_order() {
  let errors = failure(inspect_source("rules", "digraph G { work }"));
  let lines: Vec<_> = errors.lines().collect();
  assert_eq!(lines.len(), 2);
  assert!(lines[0].starts_with("error[start_node]: exactly one start"));
  assert!(lines[1].starts_with("error[terminal_node]: exactly one"));
}

#[test]
fn invalid_dot_reports_line_and_reason() {
  assert_eq!(failure(inspect_source("graph", "\ngraph G {}")), "line 2: expected digraph, found graph\n");
  assert_eq!(
    failure(inspect_source("attr", "digraph G {\n work [color=\"red\"] }")),
    "line 2: unsupported attribute color\n"
  );
}

#[test]
fn io_errors_include_path_and_reason() {
  for path in [demos().join("absent.dot"), demos()] {
    let reason = fs::read(&path).unwrap_err();
    assert_eq!(failure(inspect(&path)), format!("{}: {reason}\n", path.display()));
  }
}

#[test]
fn usage_errors() {
  for args in [&[][..], &["unknown", "file"], &["inspect"], &["inspect", "file", "extra"]] {
    let output = Command::new(env!("CARGO_BIN_EXE_fraktory")).args(args).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert_eq!(output.stderr, b"usage: fraktory inspect <path>\n");
  }
}

#[test]
fn preserves_branch_order_and_escapes_control_characters() {
  let output = inspect_source(
    "branches",
    concat!(
      r#"digraph G {
      start [shape="Mdiamond"]
      check [type="custom\nhandler"]
      exit [shape="Msquare"]
      fix
      retry
      start -> check
      check -> exit [label="Passed"]
      check -> fix [label="Failed"]
      fix -> exit [label="\"\\\n\t"#,
      "\r\0\u{1b}\u{7f}\u{85}",
      r#"界"]
      check -> retry
      retry -> exit
    }"#,
    ),
  );
  assert_eq!(output.status.code(), Some(0), "{output:?}");
  assert!(output.stderr.is_empty());
  assert_eq!(
    String::from_utf8(output.stdout).unwrap(),
    r#"start handler=start outgoing=[check]
check handler=custom\nhandler outgoing=[exit "Passed", fix "Failed", retry]
exit handler=exit outgoing=[]
fix handler=codergen outgoing=[exit "\"\\\n\t\r\u{0}\u{1b}\u{7f}\u{85}界"]
retry handler=codergen outgoing=[exit]
"#
  );
}
