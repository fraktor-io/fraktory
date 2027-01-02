//! The tools of the Fraktory repository, run as `cargo xtask <command>`.
//!
//! This crate is the thin outer layer: it reads git, GitHub, and files, runs the checks, and runs the tools. The
//! decisions live in the `fraktory-tool-decision` crate and the Quint to Lean translation in the `quint-lean` crate,
//! which do no I/O. The layering is described in `docs/tooling.md`.

use std::{env, process::ExitCode};

mod bug_pr_mbt;
mod check;
mod ci;
mod command;
mod commit_message;
mod evidence;
mod gate;
mod ignored_tests;
mod import_domain;
mod lean_audit;
mod lean_lock;
mod local_paths;
mod main_failure_issue;
mod merge_group;
mod merge_group_sweep;
mod merge_pr;
mod mutate_model;
mod npm_licenses;
mod package_cohesion;
mod quint_changes;
mod quint_lean;
mod quint_verify;
mod requirements_trace_daily;
mod trivy;
mod weekly;

const USAGE: &str = "usage: cargo xtask <check | check-local-paths | deny-fixture | npm-licenses | \
                     formal-evidence [--base <ref>] [--pr-body-file <path>] [--since <ts> --created-at <ts>] | \
                     formal-evidence --merge-group-base <sha> | check-qnt-reserved [<dir>] | \
                     lean-audit [--file <path> | --controls] | lean-lock <コマンド> [<引数>...] | \
                     import-domain <Lean のファイル> | \
                     merge-pr [--dry-run] [<PR 番号>] | \
                     gate <red|rust|quint|qnt-mutants|lean|mutants> | \
                     mutate-model [--all | --shard <index>/<total> | --check-definitions] [<変異の定義の JSON>...] | \
                     mutate-model-plan [--shards <整数>] [--github-output] | \
                     mutate-model-gate <plan-result> <shard-count> <shards-result> | \
                     mutate-model-changes <イベント名> [<base> [<output>]] | \
                     check-mutant-trace-order [--jobs <1..=16>] [--all | --changes <event> [<base>] | <変異の定義の JSON>...] | \
                     quint-lean <命令> | \
                     quint-changes <イベント名> <PR の base> <マージキューの base> | \
                     verify-model [--changed <イベント名> <PR の base> <マージキューの base>] | quint-verify <quint verify の引数...> | \
                     ci-licenses <base> | ci-checkout <pull-request|merge-group> <base> <head> | \
                     check-commits <base> <head> | commit-msg <コミットの文のファイル> | \
                     syn-check-guard [--root <ディレクトリ>] <イベント名> <PR の base> <マージキューの base> <push の前のコミット> <dispatch の base> | \
                     ci-time-margin <ジョブ名> <開始UNIX秒> <制限分数> [--now <現在UNIX秒>] | \
                     lean-changes <イベント名> <PR の base> <マージキューの base> <push の前のコミット> | \
                     veil-changes <イベント名> <PR の base> <マージキューの base> <push の前のコミット> | \
                     ci-gate <event> <workflow> <tests> <quint> <veil> <aislop> <lean> <qnt-mutants> | \
                     merge-group-sweep | \
                     check-ignored-tests [--root <ディレクトリ>] [--repo <owner/name>] [--allowlist <TSV>] [--annotate] | \
                     requirements-trace-daily [--root <ディレクトリ>] | \
                     package-cohesion [--root <dir>] [--rev <git-rev>] | \
                     bug-pr-mbt <triage|judge> --repo <owner/name> --since <RFC3339-UTC> [...] | \
                     trivy-summary <Trivy の JSON> <スキャンの名前> | \
                     trivy-summary --scan <スキャンの名前> <Trivy の JSON> <ステップ結果>... | \
                     main-failure-issue <check-registry [--root <ディレクトリ>] | sync [--dry-run] | verify [--dry-run]> | \
                     weekly-changes <イベント名> <workflow の ref> <コミット> | \
                     veil-check <Quint の仕様> <不変条件>>";

fn main() -> ExitCode {
  let mut os_args = env::args_os().skip(1);
  if os_args.next().is_some_and(|name| name == "package-cohesion") {
    return package_cohesion::run(&os_args.collect::<Vec<_>>());
  }
  // The other commands take only UTF-8: env::args panics on any other argument.
  let mut args = env::args().skip(1);
  match args.next().as_deref() {
    | Some("check") => check::run(&args.collect::<Vec<_>>()),
    | Some("check-local-paths") => local_paths::run(&args.collect::<Vec<_>>()),
    | Some("deny-fixture") if args.next().is_none() => ci::deny_fixture(),
    | Some("npm-licenses") if args.next().is_none() => npm_licenses::run(),
    | Some("formal-evidence") => evidence::run_evidence(&args.collect::<Vec<_>>()),
    | Some("check-qnt-reserved") => evidence::run_check_reserved(&args.collect::<Vec<_>>()),
    | Some("lean-audit") => lean_audit::run(&args.collect::<Vec<_>>()),
    | Some("lean-lock") => lean_lock::run(&args.collect::<Vec<_>>()),
    | Some("import-domain") => import_domain::run(&args.collect::<Vec<_>>()),
    | Some("merge-pr") => merge_pr::run(&args.collect::<Vec<_>>()),
    | Some("gate") => gate::run(&args.collect::<Vec<_>>()),
    | Some("mutate-model") => mutate_model::run(&args.collect::<Vec<_>>()),
    | Some("mutate-model-plan") => mutate_model::run_plan(&args.collect::<Vec<_>>()),
    | Some("mutate-model-gate") => mutate_model::run_gate(&args.collect::<Vec<_>>()),
    | Some("mutate-model-changes") => mutate_model::run_changes(&args.collect::<Vec<_>>()),
    | Some("check-mutant-trace-order") => mutate_model::trace_order::run(&args.collect::<Vec<_>>()),
    | Some("_quint-trace-shim") => mutate_model::trace_order::run_quint_trace_shim(&args.collect::<Vec<_>>()),
    | Some("quint-lean") => quint_lean::run(&args.collect::<Vec<_>>()),
    | Some("quint-changes") => quint_changes::run(&args.collect::<Vec<_>>()),
    | Some("verify-model") => quint_verify::run_verify_model(&args.collect::<Vec<_>>()),
    | Some("quint-verify") => quint_verify::run(&args.collect::<Vec<_>>()),
    | Some("ci-licenses") => ci::run_licenses(&args.collect::<Vec<_>>()),
    | Some("ci-checkout") => ci::run_checkout(&args.collect::<Vec<_>>()),
    | Some("check-commits") => commit_message::run_check(&args.collect::<Vec<_>>()),
    | Some("commit-msg") => commit_message::run_hook(&args.collect::<Vec<_>>()),
    | Some("syn-check-guard") => ci::run_syn_check_guard(&args.collect::<Vec<_>>()),
    | Some("ci-time-margin") => ci::run_time_margin(&args.collect::<Vec<_>>()),
    | Some("lean-changes") => ci::run_lean_changes(&args.collect::<Vec<_>>()),
    | Some("veil-changes") => ci::run_veil_changes(&args.collect::<Vec<_>>()),
    | Some("ci-gate") => ci::run_gate(&args.collect::<Vec<_>>()),
    | Some("merge-group-sweep") => merge_group_sweep::run(&args.collect::<Vec<_>>()),
    | Some("check-ignored-tests") => ignored_tests::run(&args.collect::<Vec<_>>()),
    | Some("requirements-trace-daily") => requirements_trace_daily::run(&args.collect::<Vec<_>>()),
    | Some("bug-pr-mbt") => bug_pr_mbt::run(&args.collect::<Vec<_>>()),
    | Some("trivy-summary") => trivy::run(&args.collect::<Vec<_>>()),
    | Some("main-failure-issue") => main_failure_issue::run(&args.collect::<Vec<_>>()),
    | Some("weekly-changes") => weekly::run_changes(&args.collect::<Vec<_>>()),
    | Some("veil-check") => weekly::run_veil(&args.collect::<Vec<_>>()),
    | _ => {
      eprintln!("{USAGE}");
      ExitCode::from(2)
    },
  }
}
