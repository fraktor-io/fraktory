//! `cargo xtask main-failure-issue`: the tool behind the automated issues for failing jobs of `main` (#199).
//!
//! `check-registry` keeps `.github/main-failure-workflows.toml` in step with `.github/workflows/`. `sync` handles the
//! run that `.github/workflows/main-failure-issue.yml` is notified of, and `verify` a made-up job. What to do with the
//! issues is decided by `fraktory_tool_decision::workflow::main_failure_issue`.

mod github;
mod input;
mod marker;
mod registry;
mod sync;
mod timestamp;

use std::process::ExitCode;

use fraktory_tool_decision::workflow::main_failure_issue::RunTrigger;

const USAGE: &str = "使い方: cargo xtask main-failure-issue \
                     <check-registry [--root <ディレクトリ>] | sync [--dry-run] | verify [--dry-run]>";

/// Runs `cargo xtask main-failure-issue <subcommand>`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let result = match args.iter().map(String::as_str).collect::<Vec<_>>().as_slice() {
    | ["check-registry", ..] => return registry::run_check_registry(&args[1..]),
    | ["sync"] => sync(false),
    | ["sync", "--dry-run"] => sync(true),
    | ["verify"] => verify(false),
    | ["verify", "--dry-run"] => verify(true),
    | _ => Err(USAGE.to_owned()),
  };
  match result {
    | Ok(()) => ExitCode::SUCCESS,
    | Err(message) => {
      eprintln!("{message}");
      ExitCode::from(2)
    },
  }
}

fn sync(dry_run: bool) -> Result<(), String> {
  let run = input::completed_run()?;
  if run.trigger == RunTrigger::Other {
    println!("main の push と定期実行ではないため、何もしません");
    return Ok(());
  }
  let jobs = run.repository.jobs(run.id, run.attempt, &run.url)?;
  sync::sync(&run, &jobs, dry_run)
}

fn verify(dry_run: bool) -> Result<(), String> {
  let (run, job) = input::verification()?;
  sync::sync(&run, &[job], dry_run)
}
