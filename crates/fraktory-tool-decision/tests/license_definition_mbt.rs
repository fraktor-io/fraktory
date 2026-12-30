//! Model-based tests for `models/tooling/license_definition.qnt`.

use fraktory_tool_decision::license_checks::Definition;
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct LicenseDefinitionState {
  manifest: String,
  nested: bool,
  member: bool,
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
      init => *self = Self { manifest: "cargo".into(), readable: true, ..Self::default() },
      inspectTree(file: String, sub: bool, included: bool) => {
        let name = match file.as_str() {
          "cargo" => "Cargo.toml",
          "cargoLock" => "Cargo.lock",
          "package" => "package.json",
          "lock" => "package-lock.json",
          "shrinkwrap" => "npm-shrinkwrap.json",
          // 変異検査は、この目印で driver の変換の失敗（項目 parse）と手を見分ける。
          _ => anyhow::bail!("driver parse failed: action=inspectTree unknown definition {file}"),
        };
        let path = if sub { format!("sub/{name}") } else { name.to_owned() };
        let root = Definition::from_path(b"Cargo.toml", false).unwrap();
        let tree = [root, Definition::from_path(path.as_bytes(), included).unwrap(), root];
        self.readable = Definition::first_unsupported(&tree).is_none();
        self.manifest = file;
        self.nested = sub;
        self.member = included;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/license_definition.qnt", max_samples = 32, max_steps = 16, seed = "0x207")]
fn license_definition_matches_model() -> impl Driver {
  LicenseDefinitionState::default()
}
