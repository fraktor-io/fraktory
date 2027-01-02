//! Checks the limit of the reference model `models/tooling/package_cohesion_limits.qnt` against
//! `fraktory_tool_decision::package_cohesion::find_violations`, on paths whose roles come from `classify`.

use std::{
  collections::{BTreeMap, BTreeSet},
  fmt,
};

use anyhow::{anyhow, bail};
use fraktory_tool_decision::package_cohesion::{classify, find_violations, Role, TrackedPath};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

const SRC: &str = "crates/foo/src";
const CHILD: &str = "crates/foo/src/node";
const TWIN: &str = "tools/foo/src";
const BASELINE: [&str; 3] = ["crates/base/src", "tools/base/src", "xtask/src"];

/// What a step can do and what can come of it.
const OUTCOMES: [&str; 4] = ["countLeaves pass", "countLeaves over", "countBesideChild pass", "countBesideChild over"];

/// The files with the same role directly in one directory.
#[derive(Clone, Debug, Deserialize, PartialEq, Eq, PartialOrd, Ord)]
struct Files {
  dir: String,
  role: String,
  count: usize,
}

impl Files {
  /// The paths of the files. `classify` has to give them the role that the model gives them.
  fn paths(&self) -> Result<Vec<String>> {
    let name = |i| {
      Ok(match (self.role.as_str(), i) {
        | ("Entry", 1) => "lib.rs".to_owned(),
        | ("UnitTest", 1) => "node_test.rs".to_owned(),
        | ("Parent", 1) => "node.rs".to_owned(),
        | ("Outside", 1) => "README.md".to_owned(),
        | ("Leaf", 1) => "mod.rs".to_owned(),
        | ("Leaf", 2) => "tests.rs".to_owned(),
        | ("Leaf", 3) => "ignored_tests.rs".to_owned(),
        | ("Leaf", i) => format!("leaf{i}.rs"),
        | (role, i) => bail!("no name for file {i} with the role {role}"),
      })
    };
    (1..=self.count).map(|i| Ok(format!("{}/{}", self.dir, name(i)?))).collect()
  }
}

#[derive(Clone, Debug, Deserialize, PartialEq, Eq)]
struct Violation {
  directory: String,
  members: BTreeSet<Files>,
  count: usize,
}

#[derive(Clone, Default, Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct Violations(Vec<Violation>);

/// Keeps `{:#?}` on one line, so that a difference shows the name of the state field and not of a field in it.
impl fmt::Debug for Violations {
  fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(formatter, "{:?}", self.0)
  }
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct PackageCohesionLimitsState {
  run_tracked: BTreeSet<Files>,
  violations: Violations,
}

impl State<PackageCohesionLimitsDriver> for PackageCohesionLimitsState {
  fn from_driver(driver: &PackageCohesionLimitsDriver) -> Result<Self> {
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

fn files(dir: &str, role: &str, count: usize) -> Files {
  Files { dir: dir.to_owned(), role: role.to_owned(), count }
}

fn other_files(kind: &str) -> Result<Vec<Files>> {
  Ok(match kind {
    | "nothing" => Vec::new(),
    | "entry" => vec![files(SRC, "Entry", 1)],
    | "test" => vec![files(SRC, "UnitTest", 1)],
    | "note" => vec![files(SRC, "Outside", 1)],
    | "parent" => vec![files(SRC, "Parent", 1), files(CHILD, "Outside", 1)],
    | other => bail!("driver parse failed: action=countLeaves unknown file {other}"),
  })
}

/// Counts the different `paths` by directory and by the role that `classify` gave them.
fn grouped<'a>(paths: impl Iterator<Item = &'a [u8]>, roles: &BTreeMap<&[u8], Role>) -> Result<BTreeSet<Files>> {
  let mut counts = BTreeMap::new();
  for path in paths.collect::<BTreeSet<_>>() {
    let role = roles.get(path).ok_or_else(|| anyhow!("{path:?} is not tracked"))?;
    let (dir, _) = str::from_utf8(path)?.rsplit_once('/').ok_or_else(|| anyhow!("{path:?} has no directory"))?;
    *counts.entry((dir, role_name(*role))).or_default() += 1;
  }
  Ok(counts.into_iter().map(|((dir, role), count)| files(dir, role, count)).collect())
}

struct PackageCohesionLimitsDriver {
  state: PackageCohesionLimitsState,
  /// How often each action found no violation, and how often it found some.
  seen: BTreeMap<String, u32>,
}

impl PackageCohesionLimitsDriver {
  fn new() -> Self {
    Self {
      state: PackageCohesionLimitsState::default(),
      seen: OUTCOMES.iter().map(|name| ((*name).to_owned(), 0)).collect(),
    }
  }

  fn count(&mut self, added: &[Files]) -> Result<()> {
    let baseline = BASELINE.map(|dir| files(dir, "Entry", 1));
    let paths = baseline.iter().chain(added).map(Files::paths).collect::<Result<Vec<_>>>()?.concat();
    let tracked: Vec<_> = paths.into_iter().map(|path| TrackedPath::new(path.into_bytes())).collect();
    // 役割は、モデルの宣言ではなく classify の答えを使う。
    let roles = classify(&tracked).map_err(|gap| anyhow!("{gap:?}"))?;
    let roles = tracked.iter().map(TrackedPath::as_bytes).zip(roles).collect();
    let found = find_violations(&tracked).map_err(|gap| anyhow!("{gap:?}"))?;
    let violations = found.iter().map(|violation| {
      Ok(Violation {
        directory: str::from_utf8(violation.directory())?.to_owned(),
        members: grouped(violation.members().iter().map(TrackedPath::as_bytes), &roles)?,
        count: violation.count(),
      })
    });
    self.state.violations = Violations(violations.collect::<Result<_>>()?);
    self.state.run_tracked = grouped(tracked.iter().map(TrackedPath::as_bytes), &roles)?;
    Ok(())
  }

  fn count_step(&mut self, action: &str, added: &[Files]) -> Result<()> {
    self.count(added)?;
    let outcome = if self.state.violations.0.is_empty() { "pass" } else { "over" };
    *self.seen.entry(format!("{action} {outcome}")).or_default() += 1;
    Ok(())
  }
}

/// Prints the counts after the last trace, for `--nocapture`.
impl Drop for PackageCohesionLimitsDriver {
  fn drop(&mut self) {
    println!("package_cohesion_limits outcomes: {:?}", self.seen);
  }
}

impl Driver for PackageCohesionLimitsDriver {
  type State = PackageCohesionLimitsState;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => self.count(&[])?,
      countLeaves(leaves: usize, beside: String, twin_leaves: usize) => {
        let mut added = other_files(&beside)?;
        added.extend([files(SRC, "Leaf", leaves), files(TWIN, "Leaf", twin_leaves)]);
        self.count_step("countLeaves", &added)?;
      },
      countBesideChild(leaves: usize, child_leaves: usize) => {
        let parent = files(SRC, "Parent", 1);
        self.count_step("countBesideChild", &[files(SRC, "Leaf", leaves), parent, files(CHILD, "Leaf", child_leaves)])?;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/package_cohesion_limits.qnt", max_samples = 32, max_steps = 32, seed = "42")]
fn package_cohesion_limits_matches_model() -> impl Driver {
  PackageCohesionLimitsDriver::new()
}

#[quint_run(spec = "../../models/tooling/package_cohesion_limits.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn package_cohesion_limits_matches_model_with_random_seed() -> impl Driver {
  PackageCohesionLimitsDriver::new()
}
