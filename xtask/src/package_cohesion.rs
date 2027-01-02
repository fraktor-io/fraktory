//! `cargo xtask package-cohesion`: finds the directories with too many files, and the prefixes that too many of their
//! files share, in the tree of a commit.
//!
//! The decisions live in `fraktory_tool_decision::package_cohesion`. This module reads the tracked paths from git and
//! prints what the decision returns. Only a violation exits with 1, so that a caller can tell it from a failure.

use std::{
  ffi::OsString,
  io::{self, Write},
  process::{Command, ExitCode, Stdio},
};

use fraktory_tool_decision::package_cohesion::{
  find_violations, CohesionViolation, InventoryGap, SourceRoot, TrackedPath,
};

const USAGE: &str = "使い方: cargo xtask package-cohesion [--root <dir>] [--rev <git-rev>]";

// 表示だけに使う。判定に使う上限は、判断のライブラリの LEAF_LIMIT と PREFIX_LIMIT にある。
const LEAF_LIMIT: usize = 20;
const PREFIX_LIMIT: usize = 5;

/// A hook of git sets these variables, and git would read their repository instead of the one of `--root`.
const GIT_VARIABLES: [&str; 6] = [
  "GIT_DIR",
  "GIT_WORK_TREE",
  "GIT_INDEX_FILE",
  "GIT_COMMON_DIR",
  "GIT_OBJECT_DIRECTORY",
  "GIT_ALTERNATE_OBJECT_DIRECTORIES",
];

struct Options {
  root: OsString,
  rev: String,
}

/// Runs `cargo xtask package-cohesion`.
///
/// `eprintln!` panics when nobody reads standard error, and the exit code would no longer be 2.
pub(crate) fn run(args: &[OsString]) -> ExitCode {
  let options = match parse_args(args) {
    | Ok(options) => options,
    | Err(message) => {
      let _ = writeln!(io::stderr().lock(), "package-cohesion: {message}\n{USAGE}");
      return ExitCode::from(2);
    },
  };
  match check(&options) {
    | Ok(true) => ExitCode::SUCCESS,
    | Ok(false) => ExitCode::FAILURE,
    | Err(message) => {
      let _ = writeln!(io::stderr().lock(), "package-cohesion: {message}");
      ExitCode::from(2)
    },
  }
}

fn parse_args(args: &[OsString]) -> Result<Options, String> {
  let mut root = None;
  let mut rev = None;
  let mut rest = args.iter();
  while let Some(name) = rest.next() {
    let option = match name.to_str() {
      | Some("--root") => &mut root,
      | Some("--rev") => &mut rev,
      | _ => return Err(format!("知らない引数です: {}", name.display())),
    };
    let Some(value) = rest.next().filter(|value| !value.is_empty()) else {
      return Err(format!("{} の値がありません", name.display()));
    };
    if option.replace(value.clone()).is_some() {
      return Err(format!("{} を 2 回渡しています", name.display()));
    }
  }
  let rev = rev
    .unwrap_or_else(|| "HEAD".into())
    .into_string()
    .map_err(|rev| format!("--rev の値が UTF-8 ではありません: {}", rev.display()))?;
  // git would read it as an option.
  if rev.starts_with('-') {
    return Err(format!("--rev の値が - で始まっています: {rev}"));
  }
  Ok(Options { root: root.unwrap_or_else(|| ".".into()), rev })
}

/// Prints the report, and returns whether the commit passes.
fn check(options: &Options) -> Result<bool, String> {
  let tracked = tracked_paths(options)?;
  let violations = find_violations(&tracked).map_err(describe_gap)?;
  print_report(&options.rev, tracked.len(), &violations)
    .map_err(|error| format!("結果を標準出力に書けません: {error}"))?;
  Ok(violations.is_empty())
}

/// The paths that the commit tracks under the source roots, relative to the root of the repository.
fn tracked_paths(options: &Options) -> Result<Vec<TrackedPath>, String> {
  let mut git = Command::new("git");
  for name in GIT_VARIABLES {
    git.env_remove(name);
  }
  let output = git
    .arg("-C")
    .arg(&options.root)
    .args(["ls-tree", "-rz", "--full-tree", "--name-only", &options.rev])
    .args(["--", "crates", "tools", "xtask"])
    .stderr(Stdio::inherit())
    .output()
    .map_err(|error| format!("git を起動できません: {error}"))?;
  if !output.status.success() {
    return Err(format!("git ls-tree が失敗しました（{}）", output.status));
  }
  let paths = output.stdout.split(|&byte| byte == 0).filter(|path| !path.is_empty());
  Ok(paths.map(|path| TrackedPath::new(path.to_vec())).collect())
}

fn describe_gap(gap: InventoryGap) -> String {
  match gap {
    | InventoryGap::MissingRoot(root) => format!("{} に、git が追跡しているファイルがありません", directory_of(root)),
    | InventoryGap::NoRustSource(root) => format!("{} に、src/ の下の .rs がありません", directory_of(root)),
  }
}

const fn directory_of(root: SourceRoot) -> &'static str {
  match root {
    | SourceRoot::Crates => "crates/",
    | SourceRoot::Tools => "tools/",
    | SourceRoot::Xtask => "xtask/",
  }
}

/// Names come from the repository, so their control characters are escaped before they reach a log.
fn print_report(rev: &str, tracked: usize, violations: &[CohesionViolation]) -> io::Result<()> {
  let mut out = io::stdout().lock();
  if violations.is_empty() {
    return writeln!(out, "package-cohesion: {rev} の {tracked} 件のパスに違反はありません。");
  }
  writeln!(
    out,
    "package-cohesion: {rev} に違反が {} 件あります。規則は docs/syn-check.md の「パッケージの凝集度の検査」にあります。",
    violations.len()
  )?;
  for violation in violations {
    let directory = violation.directory().escape_ascii();
    let count = violation.count();
    match violation.prefix() {
      | None => writeln!(out, "{directory}: 直下の末端のファイルが {count} 件（上限 {LEAF_LIMIT}）")?,
      | Some(prefix) => writeln!(
        out,
        "{directory}: 接頭辞 {} を共有するファイルが {count} 件（上限 {PREFIX_LIMIT}）",
        prefix.escape_ascii()
      )?,
    }
    for member in violation.members() {
      writeln!(out, "  {}", member.as_bytes().escape_ascii())?;
    }
  }
  Ok(())
}
