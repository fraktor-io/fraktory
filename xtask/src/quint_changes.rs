//! `cargo xtask quint-changes <event> <PR base> <merge group base>`, and the selection of
//! `cargo xtask verify-model --changed` with the same arguments.
//!
//! This file reads git and the imports of `models/`. `fraktory_tool_decision::workflow::quint_changes` decides.
//! Anything that cannot be read becomes an observation that makes the decision ask for every check. Both commands
//! compute the selection from the same commit, so `quint-changes` only tells CI whether to prepare Apalache.

use std::{
  collections::{BTreeMap, BTreeSet},
  fs,
  path::Path,
  process::ExitCode,
};

use fraktory_tool_decision::workflow::quint_changes::{
  decide, mark_dependents, ChangedPath, FullRunReason, ModelImport, PathKind, QuintBaseSource, VerifyScope,
};

use crate::{ci, evidence, quint_lean, quint_verify};

mod imports;

const USAGE: &str = "使い方: cargo xtask quint-changes <イベント名> <PR の base> <マージキューの base>";

/// Which models `verify-model` checks.
pub(crate) enum Selection {
  /// Every model.
  Full(FullRunReason),
  /// The models at these paths, relative to the root of the repository.
  Models(BTreeSet<String>),
}

impl Selection {
  /// Whether the checks of `model` run.
  pub(crate) fn includes(&self, model: &str) -> bool {
    match self {
      | Self::Full(_) => true,
      | Self::Models(models) => models.contains(model),
    }
  }

  /// Says what was selected and why.
  pub(crate) fn describe(&self) -> String {
    match self {
      | Self::Full(reason) => format!("すべての Apalache 検査を選んだ（{}）", explain(*reason)),
      | Self::Models(models) if models.is_empty() => "変わったモデルがないので、Apalache 検査を選ばない".to_owned(),
      | Self::Models(models) => {
        let list: Vec<&str> = models.iter().map(String::as_str).collect();
        format!("変わったモデルと、それを import するモデルの Apalache 検査を選んだ:\n{}", list.join("\n"))
      },
    }
  }
}

const fn explain(reason: FullRunReason) -> &'static str {
  match reason {
    | FullRunReason::EventAlwaysRuns => "pull_request と merge_group のほかのイベント",
    | FullRunReason::NoBase => "比べられる base がない",
    | FullRunReason::ChangesUnknown => "変更したファイルの一覧を読めない",
    | FullRunReason::InfrastructureChanged => "検査そのものが依存するファイルが変わった",
    | FullRunReason::UnknownModelChanged => "削除されたか、検査が届かない .qnt が変わった",
    | FullRunReason::ImportsUnknown => "import を読めないか、循環している",
  }
}

/// `quint-changes`: writes `changed=true` when at least one Apalache check runs.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let [event, pr_base, merge_group_base] = args else {
    eprintln!("{USAGE}");
    return ExitCode::from(2);
  };
  let selection = select(event, pr_base, merge_group_base);
  println!("{}", selection.describe());
  let any = quint_verify::checked_models().any(|model| selection.includes(model));
  ci::exit(ci::output("changed", if any { "true" } else { "false" }).map(|()| true))
}

/// Selects the models to verify for the event and its bases.
pub(crate) fn select(event: &str, pr_base: &str, merge_group_base: &str) -> Selection {
  let source = QuintBaseSource::of(event.as_bytes());
  let base = match source {
    | QuintBaseSource::PullRequest => pr_base,
    | QuintBaseSource::MergeGroup => merge_group_base,
    | QuintBaseSource::None => return Selection::Full(FullRunReason::EventAlwaysRuns),
  };
  let base_is_commit = ci::is_commit(base);
  let listing = if base_is_commit { readable(ci::changed_paths(base)) } else { None };
  let graph = readable(ModelGraph::read());
  let models = graph.as_ref().map_or(&[][..], |graph| &graph.models);
  let changed = listing.map(|listing| changed_models(&listing, models));
  let imports = graph.as_ref().map(|graph| graph.imports.as_slice());
  match decide(source, base.as_bytes(), base_is_commit, changed.as_deref(), imports, models.len()) {
    | VerifyScope::Full(reason) => Selection::Full(reason),
    | VerifyScope::Dependents => {
      let mut selected = vec![false; models.len()];
      mark_dependents(changed.as_deref().unwrap_or(&[]), imports.unwrap_or(&[]), &mut selected);
      Selection::Models(models.iter().zip(selected).filter(|(_, on)| *on).map(|(model, _)| model.clone()).collect())
    },
  }
}

/// Turns a failure into "not readable", after saying why.
fn readable<T>(result: Result<T, String>) -> Option<T> {
  result.map_err(|message| eprintln!("{message}")).ok()
}

fn changed_models(listing: &[u8], models: &[String]) -> Vec<ChangedPath> {
  let paths = listing.split(|byte| *byte == 0).filter(|path| !path.is_empty());
  let look_up = |path: &[u8]| match PathKind::of(path) {
    | PathKind::Infrastructure => ChangedPath::Infrastructure,
    | PathKind::Unrelated => ChangedPath::Unrelated,
    | PathKind::Model => {
      models.iter().position(|model| model.as_bytes() == path).map_or(ChangedPath::UnknownModel, ChangedPath::Model)
    },
  };
  paths.map(look_up).collect()
}

/// The models that a check reaches, each after the models that it imports, and the imports between them.
struct ModelGraph {
  models: Vec<String>,
  imports: Vec<ModelImport>,
}

impl ModelGraph {
  /// Reads every `.qnt` file under `models/`. A model that no check reaches is left out, so that a change to it is a
  /// change to an unknown model.
  fn read() -> Result<Self, String> {
    let root = quint_lean::repository_root()?;
    let files = read_imports(&root)?;
    let mut models = Vec::new();
    for model in quint_verify::checked_models() {
      visit(model, &files, &mut BTreeSet::new(), &mut models)?;
    }
    let index: BTreeMap<&str, usize> =
      models.iter().enumerate().map(|(index, model)| (model.as_str(), index)).collect();
    let imports = models
      .iter()
      .enumerate()
      .flat_map(|(importer, model)| files[model].iter().map(move |imported| (importer, imported)))
      .map(|(importer, imported)| ModelImport { importer, imported: index[imported.as_str()] })
      .collect();
    Ok(Self { models, imports })
  }
}

/// Appends `model` to `order` after everything that it imports. A cycle leaves an import that points backwards, which
/// `decide` rejects.
fn visit(
  model: &str,
  files: &BTreeMap<String, Vec<String>>,
  entered: &mut BTreeSet<String>,
  order: &mut Vec<String>,
) -> Result<(), String> {
  if order.iter().any(|done| done == model) || !entered.insert(model.to_owned()) {
    return Ok(());
  }
  for imported in files.get(model).ok_or_else(|| format!("{model} が見つからない"))? {
    visit(imported, files, entered, order)?;
  }
  order.push(model.to_owned());
  Ok(())
}

fn read_imports(root: &Path) -> Result<BTreeMap<String, Vec<String>>, String> {
  let mut paths = Vec::new();
  evidence::collect_qnt_files(&root.join("models"), &mut paths)?;
  let mut files = BTreeMap::new();
  for path in paths {
    let relative = path.strip_prefix(root).ok().and_then(Path::to_str);
    let name = relative.ok_or_else(|| format!("{} のパスを読めない", path.display()))?.to_owned();
    let text = fs::read_to_string(&path).map_err(|error| format!("{name} を読めない: {error}"))?;
    let sources = imports::import_sources(&text).map_err(|message| format!("{name}: {message}"))?;
    let imported: Result<Vec<_>, _> = sources.iter().map(|source| resolve(&name, source)).collect();
    files.insert(name, imported?);
  }
  Ok(files)
}

/// The path that `source` means in the file `importer`, relative to the root of the repository.
fn resolve(importer: &str, source: &str) -> Result<String, String> {
  let mut parts: Vec<&str> = importer.split('/').collect();
  parts.pop();
  for part in source.split('/') {
    match part {
      | "" | "." => {},
      | ".." if parts.pop().is_some() => {},
      | ".." => return Err(format!("{importer}: {source} はリポジトリの外を指す")),
      | name => parts.push(name),
    }
  }
  let path = parts.join("/");
  Ok(if path.ends_with(".qnt") { path } else { format!("{path}.qnt") })
}
