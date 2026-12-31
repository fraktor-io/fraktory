//! The decision of `cargo xtask commit-msg` (the `commit-msg` hook) and `cargo xtask check-commits` (CI): whether a
//! commit message is an English Conventional Commit without attribution lines.

mod decide;
mod fault;
mod verbose_diff;

pub use decide::body_fault;
pub use decide::has_japanese;
pub use decide::is_commit_type;
pub use decide::subject_fault;
pub use fault::Fault;
pub use verbose_diff::checked_message_len;
