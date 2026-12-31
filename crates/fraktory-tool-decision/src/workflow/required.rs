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

/// Whether the workflow event is `pull_request` or `merge_group`, where `qnt-mutants-attractor` and
/// `qnt-mutants-tooling` are omitted from `Main PR CI` and run on `push: main`, weekly `Verification Weekly`, and
/// manual `workflow_dispatch` instead.
const fn allows_omitted_qnt_mutants(event: &[u8]) -> bool {
  equal(event, PULL_REQUEST) || equal(event, MERGE_GROUP)
}

/// Whether `Fraktory CI Gate` passes: the reusable CI workflow, its Rust checks, Quint model checks, Veil full-state
/// checks (within sample constants and reachable states), Aislop, and Lean checks all succeeded, and both `.qnt` model
/// mutation jobs (`qnt-mutants-attractor` and `qnt-mutants-tooling`) either succeeded or were omitted on
/// `pull_request` / `merge_group` (where neither mutation job is started and both outputs are empty).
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
  qnt_mutants_attractor: &[u8],
  qnt_mutants_tooling: &[u8],
) -> bool {
  if !(succeeded(ci) && succeeded(check) && succeeded(quint) && succeeded(veil) && succeeded(aislop) && succeeded(lean))
  {
    return false;
  }
  let attractor_ok =
    succeeded(qnt_mutants_attractor) || (allows_omitted_qnt_mutants(event) && qnt_mutants_attractor.is_empty());
  if !attractor_ok {
    return false;
  }
  succeeded(qnt_mutants_tooling) || (allows_omitted_qnt_mutants(event) && qnt_mutants_tooling.is_empty())
}
