//! `cargo xtask requirements-trace-daily`: runs `mise run trace-requirements` and `mise run
//! check-attractor-spec-sections`, and reports both as a Japanese Markdown table
//! (`.github/workflows/requirements-trace-daily.yml`).
//!
//! A failure becomes an issue through `main-failure-issue.yml`, so this command neither calls GitHub nor needs a token.

use std::{
  env,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
};

use crate::{ci::step_summary, quint_lean::repository_root};

const USAGE: &str = "使い方: cargo xtask requirements-trace-daily [--root <ディレクトリ>]";
const EXCERPT_MAX_CHARS: usize = 3000;

struct CheckResult {
  name: &'static str,
  ok: bool,
  exit_code: Option<i32>,
  output: String,
}

/// Runs `cargo xtask requirements-trace-daily`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let root = match args {
    | [] => repository_root(),
    | [flag, root] if flag == "--root" => Ok(PathBuf::from(root)),
    | _ => {
      eprintln!("{USAGE}");
      return ExitCode::from(2);
    },
  };
  let root = match root {
    | Ok(root) => root,
    | Err(message) => {
      eprintln!("{message}");
      return ExitCode::from(2);
    },
  };

  // 1 つ目の検査が落ちても 2 つ目まで必ず実行し、両方の結果を要約へ載せる。
  let checks = ["trace-requirements", "check-attractor-spec-sections"].map(|task| run_mise_check(&root, task));

  let summary = render_summary(&checks);
  print!("{summary}");
  if env::var_os("GITHUB_STEP_SUMMARY").is_some() {
    if let Err(error) = step_summary(&summary) {
      eprintln!("{error}");
    }
  }
  if checks.iter().all(|check| check.ok) {
    ExitCode::SUCCESS
  } else {
    ExitCode::FAILURE
  }
}

fn run_mise_check(root: &Path, task: &'static str) -> CheckResult {
  match Command::new("mise").args(["run", task]).current_dir(root).output() {
    | Ok(output) => {
      let mut bytes = output.stdout;
      if !bytes.is_empty() && !bytes.ends_with(b"\n") && !output.stderr.is_empty() {
        bytes.push(b'\n');
      }
      bytes.extend_from_slice(&output.stderr);
      let text = String::from_utf8_lossy(&bytes).trim_end_matches('\n').to_owned();
      CheckResult { name: task, ok: output.status.success(), exit_code: output.status.code(), output: text }
    },
    | Err(error) => {
      CheckResult {
        name: task, ok: false, exit_code: None, output: format!("mise run {task} を起動できない: {error}")
      }
    },
  }
}

/// A row for each check, and then the output of each failed one, which nothing else shows.
fn render_summary(checks: &[CheckResult]) -> String {
  let mut out = String::new();
  out.push_str("## 日次の要求トレーサビリティ検査（requirements-trace-daily）\n\n");
  out.push_str("| 検査 | 結果 | 終了コード | 要約 |\n|---|---|---|---|\n");
  for CheckResult { name, ok, exit_code, output } in checks {
    let status = if *ok { "PASS" } else { "FAIL" };
    let code = exit_code.map_or_else(|| "-".to_owned(), |code| code.to_string());
    let first = output.lines().find(|line| !line.trim().is_empty()).unwrap_or("出力なし");
    out.push_str(&format!("| `{name}` | {status} | {code} | {} |\n", escape_table_cell(first)));
  }
  for CheckResult { name, output, .. } in checks.iter().filter(|check| !check.ok) {
    out.push_str(&format!("\n### `{name}` の出力抜粋\n\n```text\n{}\n```\n", truncate_excerpt(output)));
  }
  out
}

fn truncate_excerpt(text: &str) -> String {
  let trimmed = text.trim();
  if trimmed.is_empty() {
    return "(出力なし)".to_owned();
  }
  let count = trimmed.chars().count();
  if count <= EXCERPT_MAX_CHARS {
    return trimmed.to_owned();
  }
  let head: String = trimmed.chars().take(EXCERPT_MAX_CHARS).collect();
  format!("{head}\n...（以下 {} 文字を省略）", count - EXCERPT_MAX_CHARS)
}

fn escape_table_cell(text: &str) -> String {
  let trimmed = text.trim();
  let limited: String = trimmed.chars().take(120).collect();
  limited.replace('|', "\\|")
}
