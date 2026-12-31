//! The decision whether the changes can be narrowed down to some models.

use super::{ChangedPath, FullRunReason, ModelImport, QuintBaseSource, VerifyScope};
use crate::mutate_model::changes::names_commit;

/// Decides the scope of the checks.
///
/// `base_is_commit` tells whether `base` names a commit. `changed` and `imports` are `None` when they could not be
/// read. `model_count` is the number of models that the indexes in `changed` and `imports` refer to.
#[must_use]
pub const fn decide(
  source: QuintBaseSource,
  base: &[u8],
  base_is_commit: bool,
  changed: Option<&[ChangedPath]>,
  imports: Option<&[ModelImport]>,
  model_count: usize,
) -> VerifyScope {
  match source {
    | QuintBaseSource::None => return VerifyScope::Full(FullRunReason::EventAlwaysRuns),
    | QuintBaseSource::PullRequest | QuintBaseSource::MergeGroup => {},
  }
  if !base_is_commit || !names_commit(base) {
    return VerifyScope::Full(FullRunReason::NoBase);
  }
  let Some(changed) = changed else {
    return VerifyScope::Full(FullRunReason::ChangesUnknown);
  };
  if let Some(reason) = change_beyond_models(changed, model_count) {
    return VerifyScope::Full(reason);
  }
  let Some(imports) = imports else {
    return VerifyScope::Full(FullRunReason::ImportsUnknown);
  };
  if all_ordered(imports, model_count) {
    VerifyScope::Dependents
  } else {
    VerifyScope::Full(FullRunReason::ImportsUnknown)
  }
}

const fn change_beyond_models(changed: &[ChangedPath], model_count: usize) -> Option<FullRunReason> {
  let mut index = 0;
  while index < changed.len() {
    let change = changed[index];
    match change {
      | ChangedPath::Infrastructure => return Some(FullRunReason::InfrastructureChanged),
      | ChangedPath::UnknownModel => return Some(FullRunReason::UnknownModelChanged),
      | ChangedPath::Model(model) => {
        if model >= model_count {
          return Some(FullRunReason::UnknownModelChanged);
        }
      },
      | ChangedPath::Unrelated => {},
    }
    index += 1;
  }
  None
}

const fn all_ordered(imports: &[ModelImport], model_count: usize) -> bool {
  let mut index = 0;
  while index < imports.len() {
    if !imports[index].is_ordered(model_count) {
      return false;
    }
    index += 1;
  }
  true
}
