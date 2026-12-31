//! Parsed `workflow_dispatch` `inputs.jobs` filter for `.github/workflows/ci.yml`.

use crate::workflow::equal;

/// Job selector passed to `workflow_dispatch` `inputs.jobs` in `.github/workflows/ci.yml`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchJobFilter {
  /// Run all CI jobs (`all`).
  All,
  /// Run only the `check` job (`check`).
  Check,
  /// Run only the `quint` job (`quint`).
  Quint,
  /// Run only the `veil` job (`veil`).
  Veil,
  /// Run only the `aislop` job (`aislop`).
  Aislop,
  /// Run only the `lean` job (`lean`).
  Lean,
  /// Run only the `qnt-mutants-attractor` job (`qnt-mutants-attractor`).
  QntMutantsAttractor,
  /// Run only the `qnt-mutants-tooling` job (`qnt-mutants-tooling`).
  QntMutantsTooling,
  /// Unknown or empty selector; runs no jobs.
  Invalid,
}

impl DispatchJobFilter {
  /// Parses the raw `inputs.jobs` value.
  #[must_use]
  pub const fn parse(raw: &[u8]) -> Self {
    if equal(raw, b"all") {
      Self::All
    } else if equal(raw, b"check") {
      Self::Check
    } else if equal(raw, b"quint") {
      Self::Quint
    } else if equal(raw, b"veil") {
      Self::Veil
    } else if equal(raw, b"aislop") {
      Self::Aislop
    } else if equal(raw, b"lean") {
      Self::Lean
    } else if equal(raw, b"qnt-mutants-attractor") {
      Self::QntMutantsAttractor
    } else if equal(raw, b"qnt-mutants-tooling") {
      Self::QntMutantsTooling
    } else {
      Self::Invalid
    }
  }
}
