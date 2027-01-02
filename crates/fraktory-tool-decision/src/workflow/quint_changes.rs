//! The decision of `cargo xtask quint-changes` and `cargo xtask verify-model --changed`: which Quint models the job
//! `Quint models` of CI verifies with Apalache.
//!
//! [`QuintBaseSource::of`] picks the comparison base from the event (`pull_request` and `merge_group` only), and
//! [`PathKind::of`] sorts one changed path. [`decide`] either asks for every check ([`VerifyScope::Full`], the answer
//! whenever something is unknown) or for the models that depend on a changed one ([`VerifyScope::Dependents`]), which
//! [`mark_dependents`] then finds. The type check of every model, the reserved keyword check, and the check of the
//! mutant definitions run whatever this module decides.
//!
//! A model is named by its index in a list where every model comes after the models that it imports. The reference
//! model is `models/tooling/quint_changes.qnt`.

mod changed_path;
mod decide;
mod dependents;
mod full_run_reason;
mod model_import;
mod path_kind;
mod quint_base_source;
mod verify_scope;

pub use changed_path::ChangedPath;
pub use decide::decide;
pub use dependents::mark_dependents;
pub use full_run_reason::FullRunReason;
pub use model_import::ModelImport;
pub use path_kind::PathKind;
pub use quint_base_source::QuintBaseSource;
pub use verify_scope::VerifyScope;
