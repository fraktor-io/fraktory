//! `cargo xtask main-failure-issue`: the tool behind the automated issues for failing jobs of `main` (#199).
//!
//! `check-registry` keeps `.github/main-failure-workflows.toml` in step with `.github/workflows/`.

mod registry;

use std::process::ExitCode;

const USAGE: &str = "使い方: cargo xtask main-failure-issue check-registry [--root <ディレクトリ>]";

/// Runs `cargo xtask main-failure-issue <subcommand>`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  match args.split_first() {
    | Some((subcommand, rest)) if subcommand == "check-registry" => registry::run_check_registry(rest),
    | _ => {
      eprintln!("{USAGE}");
      ExitCode::from(2)
    },
  }
}
