//! Validation of `.github/main-failure-workflows.toml` against `.github/workflows/`.
//!
//! Whether every file is classified is decided by `fraktory_tool_decision::workflow::main_failure_issue`. This module
//! reads the files, and checks the names: `workflow_run` subscribes to workflows by `name:`, so a monitored name must
//! belong to exactly one file.

use std::{
  collections::BTreeMap,
  fs,
  path::{Path, PathBuf},
  process::ExitCode,
};

use fraktory_tool_decision::workflow::main_failure_issue::{
  validate_workflow_registry, RegistryFault, WorkflowListing,
};
use toml_edit::{DocumentMut, Table};

use super::USAGE;
use crate::quint_lean::repository_root;

const REGISTRY_FILE: &str = ".github/main-failure-workflows.toml";
const WORKFLOWS_DIR: &str = ".github/workflows";

/// The workflow that is notified when a monitored one completes.
const SUBSCRIBER_FILE: &str = ".github/workflows/main-failure-issue.yml";

/// The whitespace of YAML inside a line. `str::trim` would also strip other characters.
const BLANK: [char; 2] = [' ', '\t'];

const BYTE_ORDER_MARK: char = '\u{FEFF}';

struct MonitoredEntry {
  file: String,
  workflow: String,
}

struct IgnoredEntry {
  file: String,
  reason: String,
}

struct Registry {
  monitored: Vec<MonitoredEntry>,
  ignored: Vec<IgnoredEntry>,
}

pub(super) fn run_check_registry(args: &[String]) -> ExitCode {
  let root = match args {
    | [] => repository_root(),
    | [flag, root] if flag == "--root" => Ok(PathBuf::from(root)),
    | _ => {
      eprintln!("{USAGE}");
      return ExitCode::from(2);
    },
  };
  match root.and_then(|root| check_registry(&root)) {
    | Ok(count) => {
      println!("main-failure-issue workflow registry: OK ({count} workflows verified)");
      ExitCode::SUCCESS
    },
    | Err(message) => {
      eprintln!("main-failure-issue workflow registry: FAILED: {message}");
      ExitCode::FAILURE
    },
  }
}

fn check_registry(root: &Path) -> Result<usize, String> {
  let names = read_workflow_names(&root.join(WORKFLOWS_DIR))?;
  let registry = parse_registry(&read(&root.join(REGISTRY_FILE))?)?;
  check_listed_files_exist(&registry, &names)?;
  check_classification(&registry, &names)?;
  check_names(&registry, &names)?;
  check_subscriptions(&registry, &read(&root.join(SUBSCRIBER_FILE))?).map_err(|e| format!("{SUBSCRIBER_FILE}: {e}"))?;
  Ok(names.len())
}

fn read(path: &Path) -> Result<String, String> {
  fs::read_to_string(path).map_err(|error| format!("{} を読めません: {error}", path.display()))
}

/// The effective `name:` of every workflow file, by file name.
fn read_workflow_names(dir: &Path) -> Result<BTreeMap<String, String>, String> {
  let unreadable = |error| format!("{} を読めません: {error}", dir.display());
  let mut names = BTreeMap::new();
  for entry in fs::read_dir(dir).map_err(unreadable)? {
    let path = entry.map_err(unreadable)?.path();
    if !path.extension().is_some_and(|extension| extension == "yml" || extension == "yaml") {
      continue;
    }
    let file = path
      .file_name()
      .and_then(|file| file.to_str())
      .ok_or_else(|| format!("UTF-8 でないファイル名: {}", path.display()))?;
    let name = parse_workflow_name(&read(&path)?).map_err(|error| format!("{WORKFLOWS_DIR}/{file}: {error}"))?;
    names.insert(file.to_owned(), name);
  }
  if names.is_empty() {
    return Err(format!("{} にワークフローのファイルがありません", dir.display()));
  }
  Ok(names)
}

fn check_listed_files_exist(registry: &Registry, names: &BTreeMap<String, String>) -> Result<(), String> {
  let monitored = registry.monitored.iter().map(|entry| &entry.file);
  let ignored = registry.ignored.iter().map(|entry| &entry.file);
  match monitored.chain(ignored).find(|file| !names.contains_key(*file)) {
    | Some(file) => Err(format!("{REGISTRY_FILE}: `{file}` は {WORKFLOWS_DIR}/ に存在しません")),
    | None => Ok(()),
  }
}

fn check_classification(registry: &Registry, names: &BTreeMap<String, String>) -> Result<(), String> {
  let files: Vec<&String> = names.keys().collect();
  let listings: Vec<WorkflowListing> = files
    .iter()
    .map(|file| {
      let ignored: Vec<&IgnoredEntry> = registry.ignored.iter().filter(|entry| entry.file == **file).collect();
      WorkflowListing {
        monitored: registry.monitored.iter().filter(|entry| entry.file == **file).count(),
        ignored: ignored.len(),
        has_reason: ignored.iter().any(|entry| !entry.reason.trim().is_empty()),
      }
    })
    .collect();
  validate_workflow_registry(&listings).map_err(|fault| match fault {
    | RegistryFault::Unclassified(index) => {
      format!("{REGISTRY_FILE}: `{}` が monitored にも ignored にも載っていません", files[index])
    },
    | RegistryFault::Duplicated(index) => format!("{REGISTRY_FILE}: `{}` が重複して載っています", files[index]),
    | RegistryFault::MissingReason(index) => {
      format!("{REGISTRY_FILE}: ignored の `{}` に理由（reason）がありません", files[index])
    },
  })
}

/// Checks that each monitored name is the actual one, and that no other file has it. Expects classified files.
fn check_names(registry: &Registry, names: &BTreeMap<String, String>) -> Result<(), String> {
  for MonitoredEntry { file, workflow } in &registry.monitored {
    let actual = &names[file];
    if actual != workflow {
      return Err(format!(
        "{REGISTRY_FILE}: `{file}` の workflow `{workflow}` が、ファイルの name `{actual}` と一致しません"
      ));
    }
    if let Some((other, _)) = names.iter().find(|(other, name)| *other != file && *name == actual) {
      return Err(format!(
        "monitored の `{file}` と `{other}` の name がどちらも `{actual}` です。workflow_run は name で購読するため区別できません"
      ));
    }
  }
  Ok(())
}

/// Checks that `on.workflow_run.workflows` names each monitored workflow once, and nothing else.
fn check_subscriptions(registry: &Registry, yaml: &str) -> Result<(), String> {
  let mut subscribed = parse_subscriptions(yaml)?;
  let mut monitored: Vec<_> = registry.monitored.iter().map(|entry| entry.workflow.clone()).collect();
  subscribed.sort_unstable();
  monitored.sort_unstable();
  let fault = || format!("workflow_run の購読先 {subscribed:?} が monitored の {monitored:?} と一致しません");
  (subscribed == monitored).then_some(()).ok_or_else(fault)
}

/// The names in `on.workflow_run.workflows`. Expects a file whose `name:` was read, and so is its first line.
fn parse_subscriptions(yaml: &str) -> Result<Vec<String>, String> {
  let text = yaml.strip_prefix(BYTE_ORDER_MARK).unwrap_or(yaml);
  let lines: Vec<&str> = text.lines().filter(|line| !is_blank_or_comment(line)).collect();
  let items = nested(nested(nested(&lines[1..], "on")?, "workflow_run")?, "workflows")?;
  let bullet = " ".repeat(indentation(items[0])) + "- ";
  let read = |line: &&str| {
    let item = line.strip_prefix(&bullet);
    let item = item.ok_or_else(|| format!("購読先は 1 行に 1 つ `- <名前>` の形で書いてください: `{line}`"))?;
    parse_scalar(item).map_err(|fault| format!("購読先 `{item}` {fault}"))
  };
  items.iter().map(read).collect()
}

/// The lines under `key:`, which must be the first key of a block mapping. The value of an earlier key could hold lines
/// that look like this one. Never returns an empty block.
fn nested<'a, 'b>(lines: &'b [&'a str], key: &str) -> Result<&'b [&'a str], String> {
  let indent = lines.first().map_or(0, |line| indentation(line));
  let mut blocks = Vec::new();
  for block in lines.chunk_by(|_, line| indentation(line) > indent) {
    if indentation(block[0]) < indent {
      return Err(format!("字下げがそろっていません: `{}`", block[0]));
    }
    let (name, value) = split_key(block[0].trim_start_matches(' '))?;
    if name == key {
      blocks.push((value, &block[1..]));
    } else if blocks.is_empty() {
      let order = "`name:`、`on:`、`workflow_run:`、`workflows:` は、間にほかのキーを挟まずにこの順で書いてください";
      return Err(format!("{order}: `{}`", block[0]));
    }
  }
  match blocks[..] {
    | [(value, block)] if is_blank_or_comment(value) && !block.is_empty() => Ok(block),
    | _ => Err(format!("`{key}:` は 1 回だけ、次の行から字下げしたブロックで書いてください")),
  }
}

fn indentation(line: &str) -> usize {
  line.len() - line.trim_start_matches(' ').len()
}

fn parse_registry(text: &str) -> Result<Registry, String> {
  let document: DocumentMut = text.parse().map_err(|error| format!("{REGISTRY_FILE} の TOML の構文エラー: {error}"))?;
  if let Some((key, _)) = document.iter().find(|(key, _)| !matches!(*key, "monitored" | "ignored")) {
    return Err(format!("{REGISTRY_FILE}: 未知のキー `{key}`"));
  }
  let monitored = entries(&document, "monitored", "workflow")?
    .into_iter()
    .map(|(file, workflow)| match workflow {
      | Some(workflow) => Ok(MonitoredEntry { file, workflow }),
      | None => Err(format!("{REGISTRY_FILE}: monitored の `{file}` に workflow がありません")),
    })
    .collect::<Result<_, _>>()?;
  let ignored = entries(&document, "ignored", "reason")?
    .into_iter()
    .map(|(file, reason)| IgnoredEntry { file, reason: reason.unwrap_or_default() })
    .collect();
  Ok(Registry { monitored, ignored })
}

/// The `file` of each table of `[[list]]`, with the value of `detail` when the table has one.
fn entries(document: &DocumentMut, list: &str, detail: &str) -> Result<Vec<(String, Option<String>)>, String> {
  let Some(item) = document.get(list) else {
    return Ok(Vec::new());
  };
  let tables =
    item.as_array_of_tables().ok_or_else(|| format!("{REGISTRY_FILE}: `{list}` は [[{list}]] で書いてください"))?;
  tables
    .iter()
    .map(|table| {
      if let Some((key, _)) = table.iter().find(|(key, _)| *key != "file" && *key != detail) {
        return Err(format!("{REGISTRY_FILE}: {list} に未知のキー `{key}`"));
      }
      let file = string(table, "file")?.ok_or_else(|| format!("{REGISTRY_FILE}: {list} に file がありません"))?;
      Ok((file, string(table, detail)?))
    })
    .collect()
}

fn string(table: &Table, key: &str) -> Result<Option<String>, String> {
  table
    .get(key)
    .map(|item| {
      item.as_str().map(str::to_owned).ok_or_else(|| format!("{REGISTRY_FILE}: `{key}` は文字列で書いてください"))
    })
    .transpose()
}

/// The top-level `name:` of a workflow file, which must be the first key. The value of an earlier key could continue at
/// the first column, in quotes or in a flow collection, and look like the name.
///
/// Reads only a scalar that ends on the line of its key, and rejects every line that could hold the key in another form,
/// instead of guessing a name that GitHub might read differently.
fn parse_workflow_name(yaml: &str) -> Result<String, String> {
  let text = yaml.strip_prefix(BYTE_ORDER_MARK).unwrap_or(yaml).replace("\r\n", "\n");
  check_characters(&text)?;
  let mut name = None;
  let mut last_key = None;
  for line in text.split('\n').filter(|line| !is_blank_or_comment(line)) {
    if line.starts_with(BLANK) {
      match last_key {
        | Some("name") => return Err("`name:` の値が次の行に続いています。1 行で書いてください".to_owned()),
        | Some(_) => continue,
        | None => return Err("最初のキーが字下げされています。行の先頭から書いてください".to_owned()),
      }
    }
    let (key, value) = split_key(line)?;
    if last_key.is_none() && key != "name" {
      return Err(format!("最初のキーは `name:` にしてください: `{line}`"));
    }
    last_key = Some(key);
    if key != "name" {
      continue;
    }
    if name.is_some() {
      return Err("トップレベルの `name:` が重複しています".to_owned());
    }
    name = Some(parse_scalar(value).map_err(|fault| format!("`name:` {fault}"))?);
  }
  name.ok_or_else(|| "トップレベルの `name:` がありません".to_owned())
}

/// Rejects the characters that could hide a key. YAML readers may end a line at a lone carriage return, U+0085, U+2028,
/// or U+2029, but this module only at a line feed.
fn check_characters(text: &str) -> Result<(), String> {
  let is_hidden = |character: char| {
    matches!(character, BYTE_ORDER_MARK | '\u{2028}' | '\u{2029}')
      || (character.is_control() && !matches!(character, '\n' | '\t'))
  };
  match text.split('\n').zip(1..).find_map(|(line, number)| line.chars().find(|c| is_hidden(*c)).map(|c| (c, number))) {
    | Some((character, number)) => Err(format!("{number} 行目に使えない文字 {character:?} があります")),
    | None => Ok(()),
  }
}

/// The key and the value of a line of a block mapping, without its indentation.
///
/// Only a bare key is read. A quoted or explicit key, a flow mapping, a tag, an anchor, a directive, or a document
/// marker could each introduce another `name`.
fn split_key(line: &str) -> Result<(&str, &str), String> {
  line
    .split_once(':')
    .filter(|(key, value)| is_bare_key(key) && (value.is_empty() || value.starts_with(' ')))
    .ok_or_else(|| format!("行の先頭から始まる行は `<キー>:` の形で書いてください: `{line}`"))
}

fn is_bare_key(key: &str) -> bool {
  key.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
    && key.chars().all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'))
}

fn is_blank_or_comment(line: &str) -> bool {
  let line = line.trim_matches(BLANK);
  line.is_empty() || line.starts_with('#')
}

/// Reads a string that ends on its line. The error is a predicate that follows the name of the value.
fn parse_scalar(value: &str) -> Result<String, String> {
  let value = value.trim_matches(' ');
  check_no_control(value)?;
  let name = if let Some(quoted) = value.strip_prefix('"') {
    parse_double_quoted(quoted)?
  } else if let Some(quoted) = value.strip_prefix('\'') {
    parse_single_quoted(quoted)?
  } else {
    parse_plain(value)?
  };
  check_no_control(&name)?;
  if name.trim().is_empty() {
    return Err("の値が空です".to_owned());
  }
  Ok(name)
}

/// Checks the text of the file, and then the name, where an escape may have added a control character.
fn check_no_control(text: &str) -> Result<(), String> {
  if text.contains(char::is_control) {
    return Err(format!("の値に制御文字があります: {text:?}"));
  }
  Ok(())
}

fn parse_plain(value: &str) -> Result<String, String> {
  let plain = if value.starts_with('#') { "" } else { value.split(" #").next().unwrap_or(value).trim_end_matches(' ') };
  if !plain.is_empty() && !is_plain_string(plain) {
    return Err(format!("の値 `{plain}` は引用符で囲んで 1 行で書いてください"));
  }
  Ok(plain.to_owned())
}

/// Whether YAML reads the unquoted text as a string, and not as another node, a boolean, a null, or a number.
fn is_plain_string(plain: &str) -> bool {
  let is_indicator = plain.starts_with(['|', '>', '&', '*', '!', '[', ']', '{', '}', ',', '%', '@', '`'])
    || plain.strip_prefix(['-', '?', ':']).is_some_and(|rest| rest.is_empty() || rest.starts_with(' '));
  let is_mapping = plain.contains(": ") || plain.ends_with(':');
  let is_word =
    ["~", "null", "true", "false", "yes", "no", "on", "off"].iter().any(|word| plain.eq_ignore_ascii_case(word));
  !(is_indicator || is_mapping || is_word || is_number(plain))
}

fn is_number(plain: &str) -> bool {
  let unsigned = plain.strip_prefix(['+', '-']).unwrap_or(plain).to_ascii_lowercase();
  if !unsigned.starts_with(|c: char| c.is_ascii_digit() || c == '.') {
    return false;
  }
  let digits = unsigned.replace('_', "");
  let has_radix = |prefix, radix| {
    digits.strip_prefix(prefix).is_some_and(|rest| !rest.is_empty() && rest.chars().all(|c| c.is_digit(radix)))
  };
  matches!(digits.as_str(), ".inf" | ".nan")
    || has_radix("0x", 16)
    || has_radix("0o", 8)
    || has_radix("0b", 2)
    || digits.parse::<f64>().is_ok()
}

fn parse_single_quoted(quoted: &str) -> Result<String, String> {
  let mut name = String::new();
  let mut rest = quoted;
  loop {
    let (text, after) = rest.split_once('\'').ok_or_else(unclosed_quote)?;
    name.push_str(text);
    let Some(escaped) = after.strip_prefix('\'') else {
      return check_after_quote(after).map(|()| name);
    };
    name.push('\'');
    rest = escaped;
  }
}

fn parse_double_quoted(quoted: &str) -> Result<String, String> {
  let mut name = String::new();
  let mut chars = quoted.chars();
  loop {
    match chars.next().ok_or_else(unclosed_quote)? {
      | '"' => return check_after_quote(chars.as_str()).map(|()| name),
      | '\\' => {
        let (character, rest) = parse_escape(chars.as_str())?;
        name.push(character);
        chars = rest.chars();
      },
      | character => name.push(character),
    }
  }
}

/// The character of the escape whose text after the backslash starts `text`, and what follows it.
fn parse_escape(text: &str) -> Result<(char, &str), String> {
  let unsupported = || format!("に対応していないエスケープがあります: `\\{text}`");
  let mut chars = text.chars();
  let digits = match chars.next().ok_or_else(unclosed_quote)? {
    | character @ ('"' | '\\' | '/' | ' ') => return Ok((character, chars.as_str())),
    | 'x' => 2,
    | 'u' => 4,
    | 'U' => 8,
    | _ => return Err(unsupported()),
  };
  let (hex, rest) = chars.as_str().split_at_checked(digits).ok_or_else(unsupported)?;
  if !hex.bytes().all(|byte| byte.is_ascii_hexdigit()) {
    return Err(unsupported());
  }
  let character = u32::from_str_radix(hex, 16).ok().and_then(char::from_u32).ok_or_else(unsupported)?;
  Ok((character, rest))
}

fn check_after_quote(after: &str) -> Result<(), String> {
  if after.is_empty() || (after.starts_with(' ') && is_blank_or_comment(after)) {
    return Ok(());
  }
  Err(format!("の閉じ引用符の後に余分な文字があります: `{after}`"))
}

fn unclosed_quote() -> String {
  "の引用符が閉じていません".to_owned()
}
