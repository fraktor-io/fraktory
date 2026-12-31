//! Dynamic weighted-LPT shard planning, anti-skip gate evaluation, and `models/**/*.mutants.json` discovery.

#[cfg(unix)]
use std::os::unix::ffi::OsStrExt;
use std::{
  env,
  ffi::OsStr,
  fs::{self, OpenOptions},
  io::Write,
  path::Path,
  process::ExitCode,
};

use fraktory_tool_decision::mutate_model::shard::{
  effective_shard_count, mutate_model_gate_passes, next_item_in_shard, parse_shard_count, ShardSpec,
  MAX_MUTATION_SHARDS,
};

use super::{load_definition, report_error, Stop};
use crate::quint_lean::repository_root;

const PLAN_USAGE: &str = "使い方: cargo xtask mutate-model-plan [--shards <整数>] [--github-output]";
const GATE_USAGE: &str = "使い方: cargo xtask mutate-model-gate <plan-result> <shard-count> <shards-result>";

/// Runs `cargo xtask mutate-model-plan [--shards <raw>] [--github-output]`.
pub(crate) fn run_plan(args: &[String]) -> ExitCode {
  let mut raw_shards = String::new();
  let mut shards_seen = false;
  let mut github_output = false;
  let mut index = 0;
  while index < args.len() {
    match args[index].as_str() {
      | "--shards" => {
        if shards_seen {
          eprintln!("{PLAN_USAGE}");
          return ExitCode::from(2);
        }
        let Some(value) = args.get(index + 1) else {
          eprintln!("{PLAN_USAGE}");
          return ExitCode::from(2);
        };
        raw_shards.clone_from(value);
        shards_seen = true;
        index += 2;
      },
      | "--github-output" => {
        if github_output {
          eprintln!("{PLAN_USAGE}");
          return ExitCode::from(2);
        }
        github_output = true;
        index += 1;
      },
      | _ => {
        eprintln!("{PLAN_USAGE}");
        return ExitCode::from(2);
      },
    }
  }
  let Some(requested_shards) = parse_shard_count(raw_shards.as_bytes()) else {
    eprintln!(
      "変異の定義の誤り: 不正なシャード数: {raw_shards:?}（空文字または 1..={MAX_MUTATION_SHARDS} の正の整数のみ許可）"
    );
    return ExitCode::FAILURE;
  };
  let root = match repository_root() {
    | Ok(root) => root,
    | Err(message) => {
      eprintln!("{message}");
      return ExitCode::FAILURE;
    },
  };
  let (definitions, weights) = match discover_weighted_mutant_definitions(&root) {
    | Ok(plan) => plan,
    | Err(error) => return report_error(error),
  };
  let shard_count = effective_shard_count(definitions.len(), requested_shards);
  if shard_count == 0 {
    eprintln!("変異の定義の誤り: 実行するシャード数が 0 になった");
    return ExitCode::FAILURE;
  }
  let shard_indices: Vec<String> = (0..shard_count).map(|s| s.to_string()).collect();
  let matrix = format!("{{\"shard\":[{}]}}", shard_indices.join(","));
  for shard in 0..shard_count {
    let mut assigned = Vec::new();
    let mut total_weight: u64 = 0;
    let mut cursor = 0;
    while let Some(item) = next_item_in_shard(&weights, shard_count, shard, cursor) {
      assigned.push(definitions[item].as_str());
      total_weight = total_weight.saturating_add(weights[item]);
      cursor = item + 1;
    }
    eprintln!(
      "mutate-model-plan: shard {shard}/{shard_count} (weight={total_weight}, defs={}): {}",
      assigned.len(),
      assigned.join(", ")
    );
  }
  if github_output {
    let path = match env::var("GITHUB_OUTPUT") {
      | Ok(path) if !path.is_empty() => path,
      | _ => {
        eprintln!("GITHUB_OUTPUT が設定されていない");
        return ExitCode::FAILURE;
      },
    };
    let mut file = match OpenOptions::new().create(true).append(true).open(&path) {
      | Ok(file) => file,
      | Err(error) => {
        eprintln!("{path}: {error}");
        return ExitCode::FAILURE;
      },
    };
    if let Err(error) = writeln!(file, "matrix={matrix}\nshard-count={shard_count}") {
      eprintln!("{path}: {error}");
      return ExitCode::FAILURE;
    }
  } else {
    println!("matrix={matrix}");
    println!("shard-count={shard_count}");
  }
  ExitCode::SUCCESS
}

/// Runs `cargo xtask mutate-model-gate <plan-result> <shard-count> <shards-result>`.
pub(crate) fn run_gate(args: &[String]) -> ExitCode {
  let [plan_result, raw_shard_count, shards_result] = args else {
    eprintln!("{GATE_USAGE}");
    return ExitCode::from(2);
  };
  let shard_count =
    if raw_shard_count.is_empty() { 0 } else { parse_shard_count(raw_shard_count.as_bytes()).unwrap_or(0) };
  if mutate_model_gate_passes(plan_result.as_bytes(), shard_count, shards_result.as_bytes()) {
    println!("mutate-model-gate: passed (plan={plan_result}, shard-count={shard_count}, shards={shards_result})");
    return ExitCode::SUCCESS;
  }
  eprintln!(
    "mutate-model-gate: failed (plan={}, shard-count={}, shards={})",
    if plan_result.is_empty() { "<missing>" } else { plan_result.as_str() },
    if raw_shard_count.is_empty() { "<missing>" } else { raw_shard_count.as_str() },
    if shards_result.is_empty() { "<missing>" } else { shards_result.as_str() }
  );
  ExitCode::FAILURE
}

/// Recursively discovers all `*.mutants.json` files under `models/`, sorted lexicographically.
pub(super) fn discover_mutant_definitions(root: &Path) -> Result<Vec<String>, Stop> {
  let models_dir = root.join("models");
  if !models_dir.is_dir() {
    return Err(Stop::Definition("models/ ディレクトリが存在しない".to_owned()));
  }
  let mut found = Vec::new();
  collect_mutants_json(root, &models_dir, &mut found)?;
  found.sort();
  if found.is_empty() {
    return Err(Stop::Definition("models/ 配下に *.mutants.json が見つからない".to_owned()));
  }
  Ok(found)
}

/// Discovers all `models/**/*.mutants.json` sorted lexicographically and computes each definition's deterministic
/// weight (`mutants.len() * invariants.len()`, minimum 1).
fn discover_weighted_mutant_definitions(root: &Path) -> Result<(Vec<String>, Vec<u64>), Stop> {
  let definitions = discover_mutant_definitions(root)?;
  let mut weights = Vec::with_capacity(definitions.len());
  for path in &definitions {
    let definition = load_definition(root, path)?;
    let weight = (definition.mutants.len() as u64).saturating_mul(definition.invariants.len() as u64).max(1);
    weights.push(weight);
  }
  Ok((definitions, weights))
}

/// Discovers all `models/**/*.mutants.json` and selects the definitions assigned to `spec` in original sorted order.
pub(super) fn discover_shard_mutant_definitions(root: &Path, spec: ShardSpec) -> Result<Vec<String>, Stop> {
  let (definitions, weights) = discover_weighted_mutant_definitions(root)?;
  let effective = effective_shard_count(definitions.len(), spec.total());
  if effective != spec.total() {
    return Err(Stop::Definition(format!(
      "シャード総数 {} が定義数 {} を超えている（有効シャード数 {}）",
      spec.total(),
      definitions.len(),
      effective
    )));
  }
  let mut selected = Vec::new();
  let mut cursor = 0;
  while let Some(item) = next_item_in_shard(&weights, spec.total(), spec.index(), cursor) {
    selected.push(definitions[item].clone());
    cursor = item + 1;
  }
  if selected.is_empty() {
    return Err(Stop::Definition(format!(
      "シャード {}/{} に割り当てられた *.mutants.json が見つからない",
      spec.index(),
      spec.total()
    )));
  }
  Ok(selected)
}

pub(super) fn is_mutants_json_file_name(name: &OsStr) -> Result<bool, Stop> {
  #[cfg(unix)]
  {
    Ok(name.as_bytes().ends_with(b".mutants.json"))
  }
  #[cfg(not(unix))]
  {
    match name.to_str() {
      | Some(text) => Ok(text.ends_with(".mutants.json")),
      | None => Err(Stop::Tool(format!("UTF-8 でないファイル名: {}", name.to_string_lossy()))),
    }
  }
}

fn collect_mutants_json(root: &Path, dir: &Path, out: &mut Vec<String>) -> Result<(), Stop> {
  let entries = fs::read_dir(dir).map_err(|e| Stop::Tool(format!("{}: {e}", dir.display())))?;
  for entry in entries {
    let entry = entry.map_err(|e| Stop::Tool(e.to_string()))?;
    let path = entry.path();
    if path.is_dir() {
      collect_mutants_json(root, &path, out)?;
    } else if path.file_name().map(is_mutants_json_file_name).transpose()?.unwrap_or(false) {
      let rel = path.strip_prefix(root).map_err(|e| Stop::Tool(e.to_string()))?;
      let rel_str = rel.to_str().ok_or_else(|| Stop::Tool(format!("UTF-8 でないパス: {}", rel.display())))?;
      #[cfg(windows)]
      let normalized = rel_str.replace('\\', "/");
      #[cfg(not(windows))]
      let normalized = rel_str.to_owned();
      out.push(normalized);
    }
  }
  Ok(())
}
