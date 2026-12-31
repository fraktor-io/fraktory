//! Lightweight mutant definition integrity check (`--check-definitions`) without Apalache or MBT.

use std::{fs, path::Path, process::Command};

use super::{apply_replacement, contained_path, load_definition, read, run_tool, write_mutant, Scratch, Stop};
use crate::quint_lean::repository_root;

/// Validates JSON schema, unguarded invariants, unique `replace.from` matches, and `quint typecheck` for every mutant.
pub(super) fn check_definition(definition_path: &str) -> Result<(), Stop> {
  let root = repository_root().map_err(Stop::Tool)?;
  let definition = load_definition(&root, definition_path)?;
  let source = read(&root.join(&definition.spec))?;

  let unguarded: Vec<&str> = definition
    .invariants
    .iter()
    .filter(|name| !definition.mutants.iter().any(|mutant| mutant.violated_invariants.contains(name)))
    .map(String::as_str)
    .collect();
  if !unguarded.is_empty() {
    return Err(Stop::Definition(format!(
      "どの変異にも違反を宣言されていない不変条件がある: {}",
      unguarded.join(", ")
    )));
  }

  let mut mutated_sources = Vec::with_capacity(definition.mutants.len());
  for mutant in &definition.mutants {
    mutated_sources.push(apply_replacement(&source, &mutant.from, &mutant.to)?);
  }

  let copy = copy_qnt_tree(&root, &definition.spec)?;
  let base_typecheck = run_tool(Command::new("quint").args(["typecheck", &definition.spec]).current_dir(&copy.0))?;
  if !base_typecheck.success {
    return Err(Stop::Definition(format!(
      "{}: 元のモデルが型検査に通らない:\n{}",
      definition.spec, base_typecheck.output
    )));
  }

  for (mutant, mutated) in definition.mutants.iter().zip(mutated_sources.iter()) {
    write_mutant(&copy.0, &definition.spec, mutated)?;
    let typecheck = run_tool(Command::new("quint").args(["typecheck", &definition.spec]).current_dir(&copy.0))?;
    if !typecheck.success {
      return Err(Stop::Definition(format!("{}: 変異の写しが型検査に通らない:\n{}", mutant.id, typecheck.output)));
    }
  }
  println!("定義整合 OK: {definition_path}（変異 {} 件、quint typecheck 通過）", definition.mutants.len());
  Ok(())
}

/// Copies the `.qnt` files needed for `quint typecheck` of `spec` into a temporary directory.
pub(super) fn copy_qnt_tree(root: &Path, spec: &str) -> Result<Scratch, Stop> {
  let copy = Scratch::new("fraktory-check-def-")?;
  let models_dir = root.join("models");
  if models_dir.is_dir() {
    copy_qnt_dir(root, &models_dir, &copy.0)?;
  }
  let spec_src = contained_path(root, spec)?;
  if let Some(parent) = spec_src.parent() {
    if !parent.starts_with(&models_dir) {
      copy_qnt_dir(root, parent, &copy.0)?;
    }
  }
  Ok(copy)
}

fn copy_qnt_dir(root: &Path, dir: &Path, dest_root: &Path) -> Result<(), Stop> {
  let entries = fs::read_dir(dir).map_err(|e| Stop::Tool(format!("{}: {e}", dir.display())))?;
  for entry in entries {
    let entry = entry.map_err(|e| Stop::Tool(e.to_string()))?;
    let path = entry.path();
    if path.is_dir() {
      copy_qnt_dir(root, &path, dest_root)?;
    } else if path.extension().is_some_and(|ext| ext == "qnt") {
      let rel = path.strip_prefix(root).map_err(|e| Stop::Tool(e.to_string()))?;
      let target = dest_root.join(rel);
      if let Some(parent) = target.parent() {
        fs::create_dir_all(parent).map_err(|e| Stop::Tool(format!("{}: {e}", parent.display())))?;
      }
      fs::copy(&path, &target).map_err(|e| Stop::Tool(format!("{}: {e}", rel.display())))?;
    }
  }
  Ok(())
}
