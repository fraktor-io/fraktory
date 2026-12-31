//! `cargo xtask commit-msg` (the `commit-msg` hook) and `cargo xtask check-commits` (`ci.yml`, job `Rust checks`).
//!
//! Both read commit messages and hand them to `fraktory_tool_decision::commit_message`. The rules for people are
//! in `AGENTS.md`.

use std::{
  fs,
  process::{Command, ExitCode},
};

use fraktory_tool_decision::commit_message::{body_fault, checked_message_len, subject_fault, Fault};

const HOOK_USAGE: &str = "使い方: cargo xtask commit-msg <コミットの文のファイル>";
const CHECK_USAGE: &str = "使い方: cargo xtask check-commits <base> <head>";

enum CommentPrefix {
  Fixed(Vec<u8>),
  Auto,
}

/// Runs `cargo xtask commit-msg`. A merge commit passes, because a rebase merge drops it.
pub(crate) fn run_hook(args: &[String]) -> ExitCode {
  let [path] = args else {
    eprintln!("{HOOK_USAGE}");
    return ExitCode::from(2);
  };
  if git(&["rev-parse", "--verify", "-q", "MERGE_HEAD"]).is_ok() {
    return ExitCode::SUCCESS;
  }
  let raw = match fs::read(path) {
    | Ok(raw) => raw,
    | Err(error) => {
      eprintln!("commit-msg: {path}: {error}");
      return ExitCode::from(2);
    },
  };
  let checked_len = match configured_comment_prefix() {
    | CommentPrefix::Fixed(prefix) => checked_message_len(&raw, &prefix, false),
    | CommentPrefix::Auto => checked_message_len(&raw, b"#", true),
  };
  let message = &raw[..checked_len];
  // git itself aborts a commit whose message is empty.
  if message.trim_ascii().is_empty() {
    return ExitCode::SUCCESS;
  }
  let problems = problems(message);
  if problems.is_empty() {
    return ExitCode::SUCCESS;
  }
  eprintln!("commit-msg: コミットを止めました。決まりは AGENTS.md の「コミットと PR の題名」にあります。");
  for problem in problems {
    eprintln!("  - {problem}");
  }
  ExitCode::FAILURE
}

/// Runs `cargo xtask check-commits`: every commit of `<base>..<head>` except merge commits, which a rebase merge drops.
pub(crate) fn run_check(args: &[String]) -> ExitCode {
  let [base, head] = args else {
    eprintln!("{CHECK_USAGE}");
    return ExitCode::from(2);
  };
  if base.is_empty() || head.is_empty() || base.starts_with('-') || head.starts_with('-') {
    eprintln!("check-commits: base（{base}）か head（{head}）が不正です。\n{CHECK_USAGE}");
    return ExitCode::from(2);
  }
  let range = format!("{base}..{head}");
  let log = match git(&[
    "-c",
    "i18n.logOutputEncoding=UTF-8",
    "log",
    "--no-show-signature",
    "--reverse",
    "--no-merges",
    "-z",
    "--format=%H%n%B",
    &range,
    "--",
  ]) {
    | Ok(log) => log,
    | Err(error) => {
      eprintln!("check-commits: {error}");
      return ExitCode::from(2);
    },
  };
  let mut checked = 0;
  let mut rejected = 0;
  for record in log.split(|&byte| byte == 0).filter(|record| !record.is_empty()) {
    let end = record.iter().position(|&byte| byte == b'\n').unwrap_or(record.len());
    let sha = String::from_utf8_lossy(&record[..end]);
    let message = record.get(end + 1..).unwrap_or(&[]);
    checked += 1;
    let problems = problems(message);
    if problems.is_empty() {
      continue;
    }
    rejected += 1;
    for problem in problems {
      println!("::error::{sha}: {problem}");
    }
  }
  if rejected == 0 {
    println!("check-commits: {checked} 件のコミットは、どれも決まりどおりです。");
    return ExitCode::SUCCESS;
  }
  println!(
    "check-commits: {checked} 件のうち {rejected} 件が決まりに合いません。決まりは AGENTS.md の「コミットと PR の題名」にあります。"
  );
  ExitCode::FAILURE
}

/// Every line of the message that breaks a rule, with its reason.
fn problems(message: &[u8]) -> Vec<String> {
  if std::str::from_utf8(message).is_err() {
    return vec!["コミットの文が UTF-8 ではありません".to_owned()];
  }
  message
    .split(|&byte| byte == b'\n')
    .enumerate()
    .filter_map(|(index, line)| {
      let fault = if index == 0 { subject_fault(line) } else { body_fault(line) }?;
      Some(format!("{} 行目: {}: {}", index + 1, reason(fault), escape(line)))
    })
    .collect()
}

const fn reason(fault: Fault) -> &'static str {
  match fault {
    | Fault::NotConventional => "件名が Conventional Commits の形（<type>(<scope>)!: <説明>）ではありません",
    | Fault::UnknownType => "件名の型が一覧にありません",
    | Fault::Japanese => "日本語の文字があります。英語で書いてください",
    | Fault::CoAuthor => "Co-Authored-By は付けません",
    | Fault::AiSignature => "AI の署名は付けません",
  }
}

/// The line without control characters, which a workflow command or a terminal could interpret.
fn escape(line: &[u8]) -> String {
  String::from_utf8_lossy(line).chars().map(|c| if c.is_control() { ' ' } else { c }).collect()
}

fn strip_line_ending(line: &[u8]) -> &[u8] {
  let line = line.strip_suffix(b"\n").unwrap_or(line);
  line.strip_suffix(b"\r").unwrap_or(line)
}

fn configured_comment_prefix() -> CommentPrefix {
  let Ok(output) =
    Command::new("git").args(["config", "--get-regexp", "--null", r"^core\.(commentchar|commentstring)$"]).output()
  else {
    return CommentPrefix::Fixed(b"#".to_vec());
  };
  if !output.status.success() {
    return CommentPrefix::Fixed(b"#".to_vec());
  }
  let mut last_value: Option<&[u8]> = None;
  for entry in output.stdout.split(|&byte| byte == 0).filter(|entry| !entry.is_empty()) {
    let Some(newline) = entry.iter().position(|&byte| byte == b'\n') else {
      continue;
    };
    let value = strip_line_ending(&entry[newline + 1..]);
    if !value.is_empty() {
      last_value = Some(value);
    }
  }
  match last_value {
    | Some(b"auto") => CommentPrefix::Auto,
    | Some(value) => CommentPrefix::Fixed(value.to_vec()),
    | None => CommentPrefix::Fixed(b"#".to_vec()),
  }
}

fn git(args: &[&str]) -> Result<Vec<u8>, String> {
  let output = Command::new("git").args(args).output().map_err(|error| format!("git: {error}"))?;
  if output.status.success() {
    Ok(output.stdout)
  } else {
    Err(format!("git {} が失敗しました: {}", args.join(" "), String::from_utf8_lossy(&output.stderr).trim()))
  }
}
