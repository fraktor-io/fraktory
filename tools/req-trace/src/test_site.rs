//! Whether a `utest` tag sits on a test that runs: a function with the `test` attribute (a proptest function included),
//! or an action branch of an MBT driver that a `#[quint_run]` test drives, in a file that a test target compiles.
//!
//! A source file is read with the Rust lexer of `proc-macro2`, so that comments, strings, and raw strings are told
//! apart from code, and a doc comment becomes a `#[doc]` attribute. A tag is a comment, which the lexer drops, so the
//! check looks at the first token on a line after the tag.

mod line_comment;
mod source_tokens;
mod test_target;

pub use line_comment::is_line_comment;
pub use source_tokens::SourceTokens;
pub use test_target::is_compiled_by_test_target;
