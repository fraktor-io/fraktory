//! Model-based tests for `models/tooling/license_check.qnt`.

use std::{collections::BTreeSet, fmt};

use fraktory_tool_decision::license_checks::LicenseCheck;
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

// Quint Connect は状態を {:#?} で表示し、変異検査は差分の削除行から項目名を読むので、集合を項目名と同じ行に残す。
#[derive(Clone, Default, Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct Files(BTreeSet<String>);

impl fmt::Debug for Files {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct LicenseCheckState {
  files: Files,
  rust_check: bool,
  npm_check: bool,
}

impl State<LicenseCheckState> for LicenseCheckState {
  fn from_driver(driver: &LicenseCheckState) -> Result<Self> {
    Ok(driver.clone())
  }
}

impl Driver for LicenseCheckState {
  type State = Self;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self::default(),
      selectChecks(changes: BTreeSet<String>) => {
        let mut paths = Vec::new();
        for category in &changes {
          let name = match category.as_str() {
            "rust" => "crates/a/Cargo.toml",
            "npm" => "package-lock.json",
            "shared" => "deny.toml",
            "extra" => "npm-licenses.toml",
            "shrinkwrap" => "npm-shrinkwrap.json",
            "foreignLock" => "sub/yarn.lock",
            "submodule" => ".gitmodules",
            "docs" => "README.md",
            // 変異検査は、この目印で driver の変換の失敗（項目 parse）と手を見分ける。
            _ => anyhow::bail!("driver parse failed: action=selectChecks unknown file category {category}"),
          };
          paths.extend_from_slice(name.as_bytes());
          paths.push(0);
        }
        self.files = Files(changes);
        self.rust_check = LicenseCheck::Rust.required(&paths);
        self.npm_check = LicenseCheck::Npm.required(&paths);
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/license_check.qnt", max_samples = 32, max_steps = 16, seed = "0x207")]
fn license_check_matches_model() -> impl Driver {
  LicenseCheckState::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/license_check.qnt", max_samples = 200, max_steps = 16)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn license_check_matches_model_with_random_seed() -> impl Driver {
  LicenseCheckState::default()
}

#[test]
fn a_difference_in_files_names_the_field() {
  use fraktory_tool_decision::mutate_model::{ItemAt, MismatchAt};

  let state = LicenseCheckState { files: Files(["npm", "rust"].map(String::from).into()), ..Default::default() };
  let display = format!("{state:#?}");
  let line = display.lines().find(|line| line.trim_start().starts_with("files:")).unwrap();
  let output = format!("Action taken: selectChecks\nSpecification and implementation states diverge\n-{line}\n");
  let Some(MismatchAt { item: ItemAt::Field(span), .. }) = MismatchAt::read(output.as_bytes()) else {
    panic!("{output}");
  };
  assert_eq!(&output[span.range()], "files");
  assert!(line.contains(r#"{"npm", "rust"}"#), "{line}");
}
