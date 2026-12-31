//! What a changed path is, before its model is looked up.

use crate::{gate::holds_at, mutate_model::changes::under};

/// What a changed path is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathKind {
  /// The checks themselves depend on the path, or it is a file under `models/` whose role is not known.
  Infrastructure,
  /// A `.qnt` file, wherever it is.
  Model,
  /// The path cannot change the result of a check. The definitions of the mutants are here, because their own check
  /// runs every time.
  Unrelated,
}

impl PathKind {
  /// Sorts a path relative to the root of the repository.
  #[must_use]
  pub const fn of(path: &[u8]) -> Self {
    if is_infrastructure(path) {
      Self::Infrastructure
    } else if ends_with(path, b".qnt") {
      Self::Model
    } else if under(path, 0, path.len(), b"models") && !ends_with(path, b".mutants.json") {
      Self::Infrastructure
    } else {
      Self::Unrelated
    }
  }
}

const fn ends_with(path: &[u8], suffix: &[u8]) -> bool {
  path.len() >= suffix.len() && holds_at(path, path.len() - suffix.len(), suffix)
}

const fn is_infrastructure(path: &[u8]) -> bool {
  let end = path.len();
  // 定数の配列を添字で読むと Aeneas が止まるので、並べて書く（docs/lean-verification.md の「適用範囲の制約」）。
  under(path, 0, end, b"mise.toml")
    || under(path, 0, end, b"Cargo.toml")
    || under(path, 0, end, b"Cargo.lock")
    || under(path, 0, end, b".cargo")
    || under(path, 0, end, b"rust-toolchain.toml")
    || under(path, 0, end, b"xtask")
    || under(path, 0, end, b"crates/fraktory-tool-decision/Cargo.toml")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/lib.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/workflow.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/workflow/bytes.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/workflow/quint_changes.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/workflow/quint_changes")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/local_gate.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/local_gate")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/mutate_model.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/mutate_model/changes.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/mutate_model/changes")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/gate.rs")
    || under(path, 0, end, b"crates/fraktory-tool-decision/src/gate")
    || under(path, 0, end, b".github/workflows/ci.yml")
    || under(path, 0, end, b".github/workflows/main-pr-ci.yml")
    || under(path, 0, end, b".github/actions/quint-evaluator")
}
