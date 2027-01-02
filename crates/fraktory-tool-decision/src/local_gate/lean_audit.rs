//! Axiom classification, allowlist policy, and verdict decisions for `lean-audit`.

mod axiom_kind;
mod classify;
mod decide;
mod lean_audit_input;
mod lean_audit_outcome;

pub use axiom_kind::AxiomKind;
pub use classify::{classify_axiom, is_axiom_allowed};
pub use decide::decide;
pub use lean_audit_input::LeanAuditInput;
pub use lean_audit_outcome::LeanAuditOutcome;
