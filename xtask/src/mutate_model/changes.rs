//! Select mutation definitions and optionally write their NUL-separated paths for CI.

use std::process::{Command, ExitCode, Stdio};

use fraktory_tool_decision::mutate_model::changes::{
  any_relevant, decide, relevant, MutationGroup, Need, Observations, Reason, Step,
};

const USAGE: &str = "usage: mutate-model-changes.sh [--group <attractor|tooling>] <event> [<base> [<output>]]";

/// Runs the command with the arguments after `mutate-model-changes`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let (group, rest) = match args {
    | [flag, group_name, tail @ ..] if flag == "--group" => {
      let Some(parsed) = MutationGroup::parse(group_name.as_bytes()) else {
        eprintln!("変異の定義の誤り: 未知のグループ: {group_name}（attractor または tooling のみ許可）");
        return ExitCode::FAILURE;
      };
      (Some(parsed), tail)
    },
    | [flag] if flag == "--group" => {
      eprintln!("{USAGE}");
      return ExitCode::FAILURE;
    },
    | _ => (None, args),
  };
  let event = match rest.first() {
    | Some(event) if !event.is_empty() => event.as_str(),
    | _ => {
      eprintln!("{USAGE}");
      return ExitCode::FAILURE;
    },
  };
  let base = rest.get(1).map_or("", String::as_str);
  match select(group, event, base) {
    | Ok(selected) => {
      if let Some(output) = rest.get(2) {
        if let Err(error) = std::fs::write(output, &selected) {
          eprintln!("{output}: {error}");
          return ExitCode::FAILURE;
        }
      }
      println!("{}", !selected.is_empty());
      ExitCode::SUCCESS
    },
    | Err(error) => super::report_error(error),
  }
}

fn select(group: Option<MutationGroup>, event: &str, base: &str) -> Result<Vec<u8>, super::Stop> {
  let root = super::repository_root().map_err(super::Stop::Tool)?;
  let definitions = match group {
    | Some(group) => super::discover_group_mutant_definitions(&root, group)?,
    | None => super::discover_mutant_definitions(&root)?,
  };
  let mut observations = Observations::NONE;
  let mut changed = Vec::new();
  let mut selected = Vec::new();
  let mut diff_failed = false;
  let mut compared = false;
  for file in definitions {
    let targets = super::load_definition(&root, &file)?.paths.join("\0");
    let targets = targets.as_bytes();
    observations.relevant_change = None;
    let reason = loop {
      match decide(event.as_bytes(), base.as_bytes(), &observations) {
        | Step::Finish(reason) => break reason,
        | Step::Observe(Need::BaseIsCommit) => observations.base_is_commit = Some(is_commit(base)),
        | Step::Observe(Need::RelevantChange) => {
          if !compared {
            let Some(paths) = changed_paths(base) else {
              diff_failed = true;
              observations.base_is_commit = Some(false);
              continue;
            };
            changed = paths;
            compared = true;
          }
          observations.relevant_change = Some(any_relevant(&changed, targets));
        },
      }
    };
    if reason.runs() {
      selected.extend(file.bytes().chain([0]));
    }
    match reason {
      | Reason::EventAlwaysRuns => eprintln!("run {file}: {event} では全件実行"),
      | Reason::NoBase if diff_failed => eprintln!("run {file}: git diff 失敗のため全件実行"),
      | Reason::NoBase => eprintln!("run {file}: 比較できる base がないため全件実行"),
      | Reason::Unchanged => eprintln!("skip {file}: 関係する変更なし"),
      | Reason::Changed => {
        let cause =
          if any_relevant(&changed, &[]) { "共通の変更のため全件実行" } else { "対象の変更" };
        eprintln!("run {file}: {cause}");
        for path in changed.split(|byte| *byte == 0) {
          if relevant(path, 0, path.len(), targets) {
            eprintln!("  {:?}", String::from_utf8_lossy(path));
          }
        }
      },
    }
  }
  Ok(selected)
}

fn is_commit(base: &str) -> bool {
  Command::new("git")
    .args(["cat-file", "-e", &format!("{base}^{{commit}}")])
    .stdout(Stdio::null())
    .stderr(Stdio::null())
    .status()
    .is_ok_and(|status| status.success())
}

/// The paths that differ from the base to `HEAD`, each ended by a NUL byte. Without rename detection, a file moved
/// out of a relevant directory still shows its old path, as the pathspecs of the former script showed it.
fn changed_paths(base: &str) -> Option<Vec<u8>> {
  let output = match Command::new("git")
    .args(["diff", "--name-only", "--no-renames", "-z", base, "HEAD", "--"])
    .stderr(Stdio::inherit())
    .output()
  {
    | Ok(output) => output,
    | Err(error) => {
      eprintln!("git: {error}");
      return None;
    },
  };
  output.status.success().then_some(output.stdout)
}
