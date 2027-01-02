//! Checks the rules of the reference model `models/tooling/package_cohesion.qnt` against
//! `fraktory_tool_decision::package_cohesion`.

use std::{
  collections::{BTreeMap, BTreeSet},
  fmt,
};

use anyhow::bail;
use fraktory_tool_decision::package_cohesion::{classify, InventoryGap, Role, SourceRoot, TrackedPath};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

/// Every role and every gap that the model can show.
const OUTCOMES: [&str; 7] = ["Entry", "UnitTest", "Parent", "Leaf", "Outside", "MissingRoot", "NoRustSource"];

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
struct Path {
  root: String,
  dirs: Vec<String>,
  stem: String,
  ext: String,
}

impl Path {
  fn new(root: &str, dirs: &[&str], stem: &str, ext: &str) -> Self {
    let dirs = dirs.iter().map(|dir| (*dir).to_owned()).collect();
    Self { root: root.to_owned(), dirs, stem: stem.to_owned(), ext: ext.to_owned() }
  }

  fn tracked(&self) -> TrackedPath {
    let mut text = self.root.clone();
    for dir in &self.dirs {
      text.push('/');
      text.push_str(dir);
    }
    TrackedPath::new(format!("{text}/{}.{}", self.stem, self.ext).into_bytes())
  }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
struct Classified {
  path: Path,
  role: String,
}

#[derive(Clone, Default, Deserialize, PartialEq, Eq)]
struct Outcome {
  gap: String,
  gap_root: String,
  roles: BTreeSet<Classified>,
}

/// Keeps `{:#?}` on one line, so that a difference shows the name of the state field and not of a field in it.
impl fmt::Debug for Outcome {
  fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(formatter, "{}({}) {:?}", self.gap, self.gap_root, self.roles)
  }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct PackageCohesionState {
  run_tracked: BTreeSet<Path>,
  outcome: Outcome,
}

impl State<PackageCohesionDriver> for PackageCohesionState {
  fn from_driver(driver: &PackageCohesionDriver) -> Result<Self> {
    Ok(driver.state.clone())
  }
}

const fn role_name(role: Role) -> &'static str {
  match role {
    | Role::Entry => "Entry",
    | Role::UnitTest => "UnitTest",
    | Role::Parent => "Parent",
    | Role::Leaf => "Leaf",
    | Role::Outside => "Outside",
  }
}

const fn root_name(root: SourceRoot) -> &'static str {
  match root {
    | SourceRoot::Crates => "crates",
    | SourceRoot::Tools => "tools",
    | SourceRoot::Xtask => "xtask",
  }
}

fn outcome(tracked: &BTreeSet<Path>) -> Outcome {
  let paths: Vec<_> = tracked.iter().map(Path::tracked).collect();
  let (gap, root) = match classify(&paths) {
    | Ok(roles) => {
      let named = tracked.iter().zip(roles);
      let roles = named.map(|(path, role)| Classified { path: path.clone(), role: role_name(role).to_owned() });
      return Outcome { roles: roles.collect(), ..Outcome::default() };
    },
    | Err(InventoryGap::MissingRoot(root)) => ("MissingRoot", root),
    | Err(InventoryGap::NoRustSource(root)) => ("NoRustSource", root),
  };
  Outcome { gap: gap.to_owned(), gap_root: root_name(root).to_owned(), roles: BTreeSet::new() }
}

fn baseline(files: [&str; 3]) -> Result<BTreeSet<Path>> {
  let mut tracked = BTreeSet::new();
  for (root, file) in ["crates", "tools", "xtask"].into_iter().zip(files) {
    tracked.insert(match file {
      | "source" => Path::new(root, &["base", "src"], "lib", "rs"),
      | "notRust" => Path::new(root, &["base", "src"], "README", "md"),
      | "notSrc" => Path::new(root, &["base", "tests"], "base", "rs"),
      | "missing" => continue,
      | other => bail!("driver parse failed: action=reportGap unknown file {other}"),
    });
  }
  Ok(tracked)
}

fn neighbour(path: &Path, kind: &str) -> Result<Option<Path>> {
  let (dirs, stem) = match kind {
    | "child" => ([path.dirs.clone(), vec![path.stem.clone()]].concat(), "child"),
    | "note" => ([path.dirs.clone(), vec![path.stem.clone()]].concat(), "README"),
    | "grandchild" => ([path.dirs.clone(), vec![path.stem.clone(), "deep".to_owned()]].concat(), "child"),
    | "similar" => ([path.dirs.clone(), vec!["nodebar".to_owned()]].concat(), "child"),
    | "elsewhere" => (vec!["elsewhere".to_owned(), "src".to_owned(), path.stem.clone()], "child"),
    | "nothing" => return Ok(None),
    | other => bail!("driver parse failed: action=classifySource unknown neighbour {other}"),
  };
  let ext = if kind == "note" { "md" } else { "rs" };
  Ok(Some(Path { root: path.root.clone(), dirs, stem: stem.to_owned(), ext: ext.to_owned() }))
}

struct PackageCohesionDriver {
  state: PackageCohesionState,
  /// How often the path that a step picks got each role, and how often a step reported each gap.
  seen: BTreeMap<String, u32>,
}

impl PackageCohesionDriver {
  fn new() -> Self {
    let state = PackageCohesionState { run_tracked: BTreeSet::new(), outcome: Outcome::default() };
    Self { state, seen: OUTCOMES.iter().map(|name| ((*name).to_owned(), 0)).collect() }
  }

  fn classify(&mut self, tracked: BTreeSet<Path>) {
    self.state = PackageCohesionState { outcome: outcome(&tracked), run_tracked: tracked };
  }

  fn classify_picked(&mut self, path: Path, neighbour: Option<Path>) -> Result<()> {
    let mut tracked = baseline(["source"; 3])?;
    tracked.extend(neighbour);
    tracked.insert(path.clone());
    self.classify(tracked);
    let picked = self.state.outcome.roles.iter().find(|classified| classified.path == path);
    let role = picked.map_or_else(|| self.state.outcome.gap.clone(), |classified| classified.role.clone());
    *self.seen.entry(role).or_default() += 1;
    Ok(())
  }
}

/// Prints the counts after the last trace, for `--nocapture`.
impl Drop for PackageCohesionDriver {
  fn drop(&mut self) {
    println!("package_cohesion outcomes: {:?}", self.seen);
  }
}

impl Driver for PackageCohesionDriver {
  type State = PackageCohesionState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => self.classify(BTreeSet::new()),
      classifySource(root: String, dirs: Vec<String>, stem: String, beside: String) => {
        let path = Path { root, dirs, stem, ext: "rs".to_owned() };
        let neighbour = neighbour(&path, &beside)?;
        self.classify_picked(path, neighbour)?;
      },
      classifyOutside(
        reason: String,
        root: String,
        src_dirs: Vec<String>,
        other_dirs: Vec<String>,
        stem: String,
        ext: String
      ) => {
        let path = Path {
          root: if reason == "root" { "docs".to_owned() } else { root },
          dirs: if reason == "src" { other_dirs } else { src_dirs },
          stem,
          ext: if reason == "ext" { ext } else { "rs".to_owned() },
        };
        self.classify_picked(path, None)?;
      },
      reportGap(crates_file: String, tools_file: String, xtask_file: String) => {
        self.classify(baseline([&crates_file, &tools_file, &xtask_file])?);
        *self.seen.entry(self.state.outcome.gap.clone()).or_default() += 1;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/package_cohesion.qnt", max_samples = 32, max_steps = 32, seed = "42")]
fn package_cohesion_matches_model() -> impl Driver {
  PackageCohesionDriver::new()
}

#[quint_run(spec = "../../models/tooling/package_cohesion.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn package_cohesion_matches_model_with_random_seed() -> impl Driver {
  PackageCohesionDriver::new()
}
