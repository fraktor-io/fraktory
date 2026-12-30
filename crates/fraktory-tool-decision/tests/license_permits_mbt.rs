//! Model-based tests for `models/tooling/license_permits.qnt`.

use fraktory_tool_decision::license_checks::permits;
use quint_connect::{quint_run, switch, Driver, Result, State, Step};
use serde::Deserialize;

#[derive(Clone, Debug, Default, Deserialize, PartialEq, Eq)]
struct LicensePermitsState {
  kind: String,
  development: bool,
  accepted: bool,
}

impl State<LicensePermitsState> for LicensePermitsState {
  fn from_driver(driver: &LicensePermitsState) -> Result<Self> {
    Ok(driver.clone())
  }
}

impl Driver for LicensePermitsState {
  type State = Self;

  fn step(&mut self, step: &Step) -> Result {
    switch!(step {
      init => *self = Self { kind: "other".into(), ..Self::default() },
      evaluate(license: String, dev: bool) => {
        let (common, development_only) = match license.as_str() {
          "common" => (true, false),
          "dev" => (false, true),
          "other" => (false, false),
          // 変異検査は、この目印で driver の変換の失敗（項目 parse）と手を見分ける。
          _ => anyhow::bail!("driver parse failed: action=evaluate unknown license {license}"),
        };
        self.accepted = permits(common, development_only, dev);
        self.kind = license;
        self.development = dev;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/license_permits.qnt", max_samples = 32, max_steps = 16, seed = "0x207")]
fn license_permits_matches_model() -> impl Driver {
  LicensePermitsState::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/license_permits.qnt", max_samples = 200, max_steps = 16)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn license_permits_matches_model_with_random_seed() -> impl Driver {
  LicensePermitsState::default()
}
