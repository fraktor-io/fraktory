//! Read one snapshot of the merge queue and match it against the checked-out history.

use std::{env, path::Path, process::Command};

use crate::merge_pr::{format_commit_id, parse_commit_id};
use fraktory_tool_decision::{
  merge_pr::CommitId,
  workflow::{merge_group_entries, queue_pr_number, QueueEntry},
};
use quint_lean::Json;

const QUERY: &str = r#"query($owner:String!, $name:String!) {
  repository(owner:$owner, name:$name) {
    mergeQueue(branch:"main") {
      entries(first:100) {
        nodes {
          baseCommit { oid }
          headCommit { oid }
          pullRequest { number commits { totalCount } body }
        }
      }
    }
  }
}"#;

fn read(root: &Path, program: &str, args: &[&str]) -> Result<String, String> {
  let out = Command::new(program).args(args).current_dir(root).output().map_err(|e| format!("{program}: {e}"))?;
  if !out.status.success() {
    return Err(format!("{program}: {}", String::from_utf8_lossy(&out.stderr).trim()));
  }
  String::from_utf8(out.stdout).map_err(|e| e.to_string())
}

pub(crate) struct QueuedPr {
  pub(crate) number: u64,
  pub(crate) base: String,
  pub(crate) head: String,
  pub(crate) body: String,
}

fn entry(node: &Json) -> Option<(QueueEntry, &str)> {
  let pr = node.get("pullRequest")?;
  let Json::Number(number) = pr.get("number")? else { return None };
  let Json::Number(count) = pr.get("commits")?.get("totalCount")? else { return None };
  let item = QueueEntry {
    number: number.parse().ok()?,
    commits: count.parse().ok()?,
    base: parse_commit_id(node.get("baseCommit")?.get("oid")?.as_str()?)?,
    head: parse_commit_id(node.get("headCommit")?.get("oid")?.as_str()?)?,
  };
  Some((item, pr.get("body")?.as_str()?))
}

fn parent_pair(line: &str) -> Result<(CommitId, CommitId), String> {
  let invalid = || "キューの履歴にはコミットと親の SHA が 1 個ずつ必要です".to_owned();
  let (commit, parent) = line.split_once(' ').ok_or_else(invalid)?;
  Ok((parse_commit_id(commit).ok_or_else(invalid)?, parse_commit_id(parent).ok_or_else(invalid)?))
}

pub(crate) fn repository() -> Result<String, String> {
  env::var("GITHUB_REPOSITORY").map_err(|_| "GITHUB_REPOSITORY が未設定です".to_owned())
}

pub(crate) fn resolve(
  root: &Path,
  repo: &str,
  base: &str,
  head: &str,
  head_ref: &str,
) -> Result<Vec<QueuedPr>, String> {
  let (owner, name) = repo.split_once('/').ok_or("リポジトリ名が不正です")?;
  let head =
    if head == "HEAD" { read(root, "git", &["rev-parse", "HEAD"])?.trim().to_owned() } else { head.to_owned() };
  let base_id = parse_commit_id(base).ok_or("キューの base SHA が不正です")?;
  let head_id = parse_commit_id(&head).ok_or("キューの head SHA が不正です")?;
  let (from, to) = queue_pr_number(head_ref.as_bytes()).ok_or("キューの ref が不正です")?;
  let last = head_ref[from..to].parse::<u64>().map_err(|_| "キューの PR 番号が不正です")?;
  let history =
    read(root, "git", &["rev-list", "--reverse", "--first-parent", "--parents", &format!("{base}..{head}")])?
      .lines()
      .map(parent_pair)
      .collect::<Result<Vec<_>, _>>()?;
  let raw = read(
    root,
    "gh",
    &[
      "api",
      "graphql",
      "-f",
      &format!("query={QUERY}"),
      "-f",
      &format!("owner={owner}"),
      "-f",
      &format!("name={name}"),
      "--jq",
      ".data.repository.mergeQueue.entries.nodes",
    ],
  )?;
  let json = Json::read("mergeQueue", &raw).map_err(|e| e.to_string())?;
  let nodes = json.as_array().ok_or("キューの一覧を読めません")?;
  let mut entries = Vec::new();
  let mut bodies = Vec::new();
  for node in nodes {
    if matches!(node.get("headCommit"), Some(Json::Null)) {
      continue;
    }
    let (item, body) = entry(node).ok_or("キューの PR またはコミットが不明です")?;
    entries.push(item);
    bodies.push(body);
  }
  let (start, end) = merge_group_entries(&entries, base_id, head_id, last, &history)
    .ok_or_else(|| format!("{base}..{head} を覆う PR が 0 件、またはキューと履歴が一致しません ({head_ref})"))?;
  Ok(
    entries[start..end]
      .iter()
      .zip(&bodies[start..end])
      .map(|(item, body)| QueuedPr {
        number: item.number,
        base: format_commit_id(item.base),
        head: format_commit_id(item.head),
        body: (*body).to_owned(),
      })
      .collect(),
  )
}
