//! `cargo xtask check`: the light checks to run locally before opening a pull request.
//!
//! Heavy checks (workspace tests, Quint verification, mutation tests, Lean) run only in pull request CI, so this gate
//! stays fast enough to run on every machine without a shared queue.

use std::{
  fs,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
};

use crate::{local_paths, quint_lean, quint_verify::exit_code};

const USAGE: &str = "使い方: cargo xtask check";
const HOOKS: &[(&str, &str)] = &[("pre-push", ".githooks/pre-push"), ("commit-msg", ".githooks/commit-msg")];

/// One light check command.
struct Step {
  name: &'static str,
  program: &'static str,
  args: &'static [&'static str],
}

const STEPS: &[Step] = &[
  Step { name: "Rust formatting", program: "cargo", args: &["fmt", "--all", "--check"] },
  Step {
    name: "Clippy",
    program: "cargo",
    args: &["clippy", "--workspace", "--all-targets", "--locked", "--", "-D", "warnings"],
  },
  Step { name: "Attractor spec sections", program: "bash", args: &["scripts/attractor-spec-sections.sh"] },
  Step { name: "TAKT generated files", program: "node", args: &["scripts/takt-generate.mjs", "--check"] },
];

/// Runs `cargo xtask check`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  if !args.is_empty() {
    eprintln!("{USAGE}");
    return ExitCode::from(2);
  }

  let root = match quint_lean::repository_root() {
    | Ok(dir) => dir,
    | Err(error) => {
      eprintln!("{error}");
      return ExitCode::from(2);
    },
  };

  if let Err(code) = check_hooks_installed(&root) {
    return code;
  }

  for step in STEPS {
    eprintln!("==> {}", step.name);
    match Command::new(step.program).args(step.args).current_dir(&root).status() {
      | Ok(status) if status.success() => {},
      | Ok(status) => {
        eprintln!("検査が失敗した（{}）", step.name);
        return exit_code(status);
      },
      | Err(error) => {
        eprintln!("{} を起動できない（{}）: {error}", step.program, step.name);
        return ExitCode::FAILURE;
      },
    }
  }
  eprintln!("==> Local home paths");
  local_paths::check(&root)
}

fn check_hooks_installed(root: &Path) -> Result<(), ExitCode> {
  let hooks_path_setting = configured_hooks_path(root);

  let mut ok = true;
  for &(name, source) in HOOKS {
    let Ok(expected) = fs::read(root.join(source)) else {
      eprintln!("{source} を読めません。");
      return Err(ExitCode::from(2));
    };
    let hook = resolve_hook_path(root, name)?;
    if is_current_hook(&hook, &expected) {
      continue;
    }
    ok = false;
    if let Some(raw) = &hooks_path_setting {
      eprintln!(
        "core.hooksPath={raw} の {name} フック（{}）が入っていないか、実行権限または内容が {source} と違います。`git config --unset core.hooksPath && mise run install-hooks` で入れ直してください。",
        hook.display()
      );
    } else {
      eprintln!(
        "{name} フック（{}）が入っていないか、実行権限または内容が {source} と違います。`mise run install-hooks` で入れ直してください。",
        hook.display()
      );
    }
  }
  if ok {
    Ok(())
  } else {
    Err(ExitCode::from(2))
  }
}

fn configured_hooks_path(root: &Path) -> Option<String> {
  let out = Command::new("git").args(["config", "--get", "core.hooksPath"]).current_dir(root).output().ok()?;
  if out.status.success() {
    Some(String::from_utf8_lossy(&out.stdout).trim().to_owned())
  } else {
    None
  }
}

fn resolve_hook_path(root: &Path, name: &str) -> Result<PathBuf, ExitCode> {
  let rel = format!("hooks/{name}");
  let out =
    Command::new("git").args(["rev-parse", "--path-format=absolute", "--git-path", &rel]).current_dir(root).output();
  let Ok(out) = out else {
    eprintln!("git rev-parse --git-path {rel} を実行できません。");
    return Err(ExitCode::from(2));
  };
  if !out.status.success() {
    eprintln!("git リポジトリの {name} フックのパスを確認できません。");
    return Err(ExitCode::from(2));
  }
  let resolved = String::from_utf8_lossy(&out.stdout).trim().to_owned();
  if resolved.is_empty() {
    eprintln!("git リポジトリの {name} フックのパスが空です。");
    return Err(ExitCode::from(2));
  }
  Ok(PathBuf::from(resolved))
}

fn is_current_hook(path: &Path, expected: &[u8]) -> bool {
  is_owner_executable(path) && fs::read(path).is_ok_and(|content| content == expected)
}

#[cfg(unix)]
fn is_owner_executable(path: &Path) -> bool {
  use std::os::unix::fs::PermissionsExt;
  path.metadata().is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o100 != 0)
}

#[cfg(not(unix))]
fn is_owner_executable(path: &Path) -> bool {
  path.is_file()
}
