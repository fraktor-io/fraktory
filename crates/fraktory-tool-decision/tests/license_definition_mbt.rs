//! Model-based tests for `models/tooling/license_definition.qnt`.

use fraktory_tool_decision::license_checks::{Definition, FileMode, TreeEntry};
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct LicenseDefinitionState {
  manifest: String,
  nested: bool,
  member: bool,
  mode: String,
  readable: bool,
}

impl State<LicenseDefinitionState> for LicenseDefinitionState {
  fn from_driver(driver: &LicenseDefinitionState) -> Result<Self> {
    Ok(driver.clone())
  }
}

impl Driver for LicenseDefinitionState {
  type State = Self;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self { manifest: "cargo".into(), mode: "100644".into(), readable: true, ..Self::default() },
      inspectTree(file: String, sub: bool, included: bool, bits: String) => {
        let name = match file.as_str() {
          "cargo" => "Cargo.toml",
          "cargoLock" => "Cargo.lock",
          "package" => "package.json",
          "lock" => "package-lock.json",
          "shrinkwrap" => "npm-shrinkwrap.json",
          "foreignLock" => "yarn.lock",
          "policy" => "deny.toml",
          "other" => "README.md",
          // 変異検査は、この目印で driver の変換の失敗（項目 parse）と手を見分ける。
          _ => anyhow::bail!("driver parse failed: action=inspectTree unknown definition {file}"),
        };
        let path = if sub { format!("sub/{name}") } else { name.to_owned() };
        let entry = |mode: &str, path: &str, member| {
          TreeEntry::new(FileMode::of(mode.as_bytes()), Definition::from_path(path.as_bytes(), member))
        };
        let root = entry("100644", "Cargo.toml", false);
        let tree = [root, entry(&bits, &path, included), root];
        self.readable = TreeEntry::first_unsupported(&tree).is_none();
        self.manifest = file;
        self.nested = sub;
        self.member = included;
        self.mode = bits;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/license_definition.qnt", max_samples = 32, max_steps = 16, seed = "0x207")]
fn license_definition_matches_model() -> impl Driver {
  LicenseDefinitionState::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/license_definition.qnt", max_samples = 200, max_steps = 16)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn license_definition_matches_model_with_random_seed() -> impl Driver {
  LicenseDefinitionState::default()
}
