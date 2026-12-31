//! Whether the jobs that a required check needs succeeded.

use super::equal;

const SUCCESS: &[u8] = b"success";
const PULL_REQUEST: &[u8] = b"pull_request";
const MERGE_GROUP: &[u8] = b"merge_group";

/// Whether a job or step result (`needs.<job>.result`, `steps.<step>.outcome`) is exactly `success`. A missing result
/// (the empty string) and every other result (`failure`, `cancelled`, `skipped`) is not.
#[must_use]
pub const fn succeeded(result: &[u8]) -> bool {
  equal(result, SUCCESS)
}

/// Whether the workflow event is `pull_request` or `merge_group`, where `qnt-mutants-plan` / `qnt-mutants` /
/// `qnt-mutants-gate` are omitted from `Main PR CI` and run on `push: main`, weekly `Verification Weekly`, and
/// manual `workflow_dispatch` instead.
const fn allows_omitted_qnt_mutants(event: &[u8]) -> bool {
  equal(event, PULL_REQUEST) || equal(event, MERGE_GROUP)
}

/// Whether `Fraktory CI Gate` passes: the reusable CI workflow, its Rust checks, Quint model checks, Veil full-state
/// checks (within sample constants and reachable states), Aislop, and Lean checks all succeeded, and the `.qnt` model
/// mutation gate (`qnt-mutants-result`) either succeeded or was omitted on `pull_request` / `merge_group` (where the
/// mutation pipeline is not started and its output is empty).
#[must_use]
#[allow(clippy::too_many_arguments)]
pub const fn all_succeeded(
  event: &[u8],
  ci: &[u8],
  check: &[u8],
  quint: &[u8],
  veil: &[u8],
  aislop: &[u8],
  lean: &[u8],
  qnt_mutants: &[u8],
) -> bool {
  if !(succeeded(ci) && succeeded(check) && succeeded(quint) && succeeded(veil) && succeeded(aislop) && succeeded(lean))
  {
    return false;
  }
  succeeded(qnt_mutants) || (allows_omitted_qnt_mutants(event) && qnt_mutants.is_empty())
}
