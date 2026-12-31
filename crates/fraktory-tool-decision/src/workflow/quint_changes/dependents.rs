//! The changed models and the models that import them.

use super::{ChangedPath, ModelImport};

/// Sets `selected` for every changed model and for every model that imports a selected one, directly or through
/// others. A model that is already selected stays selected.
///
/// One pass over the models in order is enough, because [`super::decide`] returns [`super::VerifyScope::Dependents`]
/// only when every model comes after the models that it imports.
pub const fn mark_dependents(changed: &[ChangedPath], imports: &[ModelImport], selected: &mut [bool]) {
  mark_changed(changed, selected);
  let mut model = 0;
  while model < selected.len() {
    if imports_selected(model, imports, selected) {
      selected[model] = true;
    }
    model += 1;
  }
}

const fn mark_changed(changed: &[ChangedPath], selected: &mut [bool]) {
  let mut index = 0;
  while index < changed.len() {
    let change = changed[index];
    if let ChangedPath::Model(model) = change {
      if model < selected.len() {
        selected[model] = true;
      }
    }
    index += 1;
  }
}

const fn imports_selected(model: usize, imports: &[ModelImport], selected: &[bool]) -> bool {
  let mut index = 0;
  while index < imports.len() {
    let import = imports[index];
    if import.importer == model && import.imported < selected.len() && selected[import.imported] {
      return true;
    }
    index += 1;
  }
  false
}
