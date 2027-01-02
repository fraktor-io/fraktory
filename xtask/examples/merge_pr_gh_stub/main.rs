//! Deterministic Rust `gh` CLI stub for `xtask merge-pr` integration tests.
//!
//! Reads and mutates `GH_STUB_DIR/state.json`, appends every invocation to `GH_STUB_DIR/calls`, verifies every
//! `--jq` filter that `xtask merge-pr` passes, and responds to `pr view`, `pr checks`, `repo view`,
//! `api`, and `pr merge` without shelling out to `jq`.

use std::{
  env,
  fs::OpenOptions,
  io::Write,
  path::{Path, PathBuf},
  process::{Command, ExitCode},
};

use xtask_testkit::gh_stub::{load_state, save_state, CommentRecord, PullRequestRecord, StubState, CALLS_FILE};

const PR_VIEW_JQ: &str = r#""\(.number) \(.headRefOid) \(.state)""#;
const PR_CHECKS_JQ: &str = r#".[] | "\(.bucket) \(.name)""#;
const REPO_VIEW_JQ: &str = r#""\(.owner.login) \(.name)""#;
const THREADS_JQ: &str =
  r#".data.repository.pullRequest.reviewThreads | "\(.totalCount) \([.nodes[] | select(.isResolved | not)] | length)""#;
const COMMENTS_JQ: &str = ".[] | {login: .user.login, body}";
const CHECK_RUNS_JQ: &str = ".check_runs[] | {id, app: .app.slug, status, conclusion, title: .output.title, started: (.started_at | if . == null then null else fromdateiso8601 end)}";
const READY_JQ: &str = ".data.repository.pullRequest | if .isDraft then null else (.timelineItems.nodes[0].createdAt // .createdAt) | fromdateiso8601 end";
const VIEWER_JQ: &str = ".data.viewer.login";
const MERGE_QUEUE_JQ: &str =
  r#".data.repository.pullRequest | "\(.id) \(.isMergeQueueEnabled) \(.isInMergeQueue) \(.headRefOid)""#;
const AFTER_MERGE_JQ: &str =
  r#".data.repository.pullRequest | "\(.state) \(.isInMergeQueue) \(.autoMergeRequest != null) \(.headRefOid)""#;
const ENQUEUE_JQ: &str = r#".data.enqueuePullRequest.mergeQueueEntry.state // """#;

fn main() -> ExitCode {
  let args: Vec<String> = env::args().skip(1).collect();
  let Some(dir) = env::var_os("GH_STUB_DIR").map(PathBuf::from) else {
    eprintln!("GH_STUB_DIR is not set");
    return ExitCode::FAILURE;
  };
  if let Err(error) = append_call(&dir, &args.join(" ")) {
    eprintln!("{error}");
    return ExitCode::FAILURE;
  }
  let mut stub = match load_state(&dir) {
    | Ok(state) => state,
    | Err(error) => {
      eprintln!("{error}");
      return ExitCode::FAILURE;
    },
  };
  let (jq_filter, positional) = extract_jq_filter(&args);
  let code = dispatch(&dir, &mut stub, jq_filter.as_deref(), &positional);
  ExitCode::from(code)
}

fn append_call(dir: &Path, line: &str) -> Result<(), String> {
  let path = dir.join(CALLS_FILE);
  let mut file = OpenOptions::new()
    .create(true)
    .append(true)
    .open(&path)
    .map_err(|error| format!("failed to open {}: {error}", path.display()))?;
  writeln!(file, "{line}").map_err(|error| format!("failed to write {}: {error}", path.display()))
}

fn extract_jq_filter(args: &[String]) -> (Option<String>, Vec<String>) {
  let mut filter = None;
  let mut rest = Vec::with_capacity(args.len());
  let mut i = 0;
  while i < args.len() {
    if args[i] == "--jq" {
      if let Some(value) = args.get(i + 1) {
        filter = Some(value.clone());
        i += 2;
        continue;
      }
    }
    rest.push(args[i].clone());
    i += 1;
  }
  (filter, rest)
}

fn require_jq(command: &str, actual: Option<&str>, expected: &str) -> Result<(), u8> {
  if actual == Some(expected) {
    Ok(())
  } else {
    eprintln!("gh のスタブ: {command} の --jq が期待と違う (got={actual:?}, expected={expected:?})");
    Err(1)
  }
}

fn dispatch(dir: &Path, state: &mut StubState, jq_filter: Option<&str>, args: &[String]) -> u8 {
  let first = args.first().map(String::as_str);
  let second = args.get(1).map(String::as_str);
  match (first, second) {
    | (Some("pr"), Some("view")) => handle_pr_view(state, jq_filter, &args[2..]),
    | (Some("pr"), Some("checks")) => handle_pr_checks(state, jq_filter),
    | (Some("repo"), Some("view")) => handle_repo_view(jq_filter),
    | (Some("api"), _) => handle_api(dir, state, jq_filter, &args[1..]),
    | (Some("pr"), Some("merge")) => handle_pr_merge(dir, state, &args[2..]),
    | _ => {
      eprintln!("gh のスタブが知らない呼び出し: {}", args.join(" "));
      1
    },
  }
}

fn handle_pr_view(state: &StubState, jq_filter: Option<&str>, args: &[String]) -> u8 {
  if let Err(code) = require_jq("pr view", jq_filter, PR_VIEW_JQ) {
    return code;
  }
  let number = match args.first().map(String::as_str) {
    | Some(arg) if !arg.is_empty() && !arg.starts_with("--") => match arg.parse::<u64>() {
      | Ok(n) => n,
      | Err(_) => {
        eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {arg}.");
        return 1;
      },
    },
    | _ => {
      let branch = current_git_branch();
      let Some(&number) = state.branches.get(&branch) else {
        eprintln!("no pull requests found for branch \"{branch}\"");
        return 1;
      };
      number
    },
  };
  let Some(pr) = state.pull_requests.get(&number) else {
    eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {number}.");
    return 1;
  };
  println!("{} {} {}", pr.number, pr.head_ref_oid, pr.state);
  0
}

fn current_git_branch() -> String {
  Command::new("git")
    .args(["branch", "--show-current"])
    .output()
    .ok()
    .filter(|output| output.status.success())
    .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_owned())
    .unwrap_or_default()
}

fn handle_pr_checks(state: &StubState, jq_filter: Option<&str>) -> u8 {
  if let Err(code) = require_jq("pr checks", jq_filter, PR_CHECKS_JQ) {
    return code;
  }
  let mut has_fail = false;
  let mut has_pending = false;
  for check in &state.checks {
    if check.bucket == "absent" {
      continue;
    }
    if check.bucket == "fail" {
      has_fail = true;
    } else if check.bucket == "pending" {
      has_pending = true;
    }
    println!("{} {}", check.bucket, check.name);
  }
  if has_fail {
    1
  } else if has_pending {
    8
  } else {
    0
  }
}

fn handle_repo_view(jq_filter: Option<&str>) -> u8 {
  if let Err(code) = require_jq("repo view", jq_filter, REPO_VIEW_JQ) {
    return code;
  }
  // Matches real `gh repo view` without arguments: ignores `GH_REPO` and inspects `origin`.
  let output = Command::new("git").args(["remote", "get-url", "origin"]).output();
  let url = match output {
    | Ok(out) if out.status.success() => String::from_utf8_lossy(&out.stdout).trim().to_owned(),
    | _ => {
      eprintln!("no git remotes found");
      return 1;
    },
  };
  if url.is_empty() {
    eprintln!("no git remotes found");
    return 1;
  }
  let trimmed = url.strip_suffix(".git").unwrap_or(&url);
  let after_host = trimmed
    .split_once("github.com:")
    .or_else(|| trimmed.split_once("github.com/"))
    .map(|(_, rest)| rest)
    .unwrap_or(trimmed);
  let Some((owner, name)) = after_host.split_once('/') else {
    eprintln!("could not parse owner/name from origin URL: {url}");
    return 1;
  };
  println!("{owner} {name}");
  0
}

#[derive(Default)]
struct ApiArgs {
  endpoint: String,
  method: Option<String>,
  body: Option<String>,
  hostname: Option<String>,
  owner: Option<String>,
  name: Option<String>,
  number: Option<u64>,
  query: Option<String>,
  pull_request_id: Option<String>,
  expected_head_oid: Option<String>,
}

fn parse_api_args(args: &[String]) -> ApiArgs {
  let mut parsed = ApiArgs::default();
  let mut i = 0;
  while i < args.len() {
    match args[i].as_str() {
      | "-X" | "--method" => {
        parsed.method = args.get(i + 1).cloned();
        i += 2;
      },
      | "-H" | "--header" => {
        i += 2;
      },
      | "--hostname" => {
        parsed.hostname = args.get(i + 1).cloned();
        i += 2;
      },
      | "-f" | "-F" | "--field" | "--raw-field" => {
        if let Some(pair) = args.get(i + 1) {
          if let Some(value) = pair.strip_prefix("number=") {
            parsed.number = value.parse().ok();
          } else if let Some(value) = pair.strip_prefix("query=") {
            parsed.query = Some(value.to_owned());
          } else if let Some(value) = pair.strip_prefix("pullRequestId=") {
            parsed.pull_request_id = Some(value.to_owned());
          } else if let Some(value) = pair.strip_prefix("expectedHeadOid=") {
            parsed.expected_head_oid = Some(value.to_owned());
          } else if let Some(value) = pair.strip_prefix("body=") {
            parsed.body = Some(value.to_owned());
          } else if let Some(value) = pair.strip_prefix("owner=") {
            parsed.owner = Some(value.to_owned());
          } else if let Some(value) = pair.strip_prefix("name=") {
            parsed.name = Some(value.to_owned());
          }
        }
        i += 2;
      },
      | "--paginate" => {
        i += 1;
      },
      | flag if flag.starts_with('-') => {
        i += 1;
      },
      | value => {
        if parsed.endpoint.is_empty() {
          parsed.endpoint = value.trim_start_matches('/').to_owned();
        }
        i += 1;
      },
    }
  }
  parsed
}

fn handle_api(dir: &Path, state: &mut StubState, jq_filter: Option<&str>, args: &[String]) -> u8 {
  let api = parse_api_args(args);
  let gh_repo = env::var("GH_REPO").unwrap_or_default();
  let want_hostname = (gh_repo.matches('/').count() >= 2).then_some("github.com");
  if api.hostname.as_deref() != want_hostname {
    eprintln!("gh api の --hostname が「{}」で、GH_REPO（{gh_repo}）と合わない", api.hostname.as_deref().unwrap_or(""));
    return 1;
  }

  if api.endpoint == "graphql" {
    return handle_graphql(dir, state, jq_filter, &api);
  }
  handle_rest(dir, state, jq_filter, &api)
}

fn handle_rest(dir: &Path, state: &mut StubState, jq_filter: Option<&str>, api: &ApiArgs) -> u8 {
  let path = api.endpoint.split_once('?').map_or(api.endpoint.as_str(), |(path, _)| path);
  let parts: Vec<&str> = path.split('/').collect();
  let ["repos", owner, name, kind, id, resource] = parts[..] else {
    eprintln!("gh のスタブが知らない REST の呼び出し: {}", api.endpoint);
    return 1;
  };
  if state.expected_repository.as_ref().is_some_and(|expected| *expected != format!("{owner}/{name}")) {
    eprintln!("gh: Not Found (HTTP 404)");
    return 1;
  }
  match (kind, resource, api.method.as_deref()) {
    | ("issues", "comments", Some("POST")) => post_comment(dir, state, id, api),
    | ("issues", "comments", None) => {
      if let Err(code) = require_jq("api comments", jq_filter, COMMENTS_JQ) {
        return code;
      }
      let (Some(comments), Ok(number)) = (&state.comments, id.parse::<u64>()) else {
        eprintln!("gh: Server Error (HTTP 502)");
        return 1;
      };
      for comment in comments.get(&number).into_iter().flatten() {
        println!("{}", serde_json::json!(comment));
      }
      0
    },
    | ("commits", "check-runs", None) => {
      if let Err(code) = require_jq("api check-runs", jq_filter, CHECK_RUNS_JQ) {
        return code;
      }
      let (Some(runs), true) = (&state.check_runs, state.pull_requests.values().any(|pr| pr.head_ref_oid == id)) else {
        eprintln!("gh: No commit found for SHA: {id} (HTTP 422)");
        return 1;
      };
      for run in runs {
        println!("{}", serde_json::json!(run));
      }
      0
    },
    | _ => {
      eprintln!("gh のスタブが知らない REST の呼び出し: {}", api.endpoint);
      1
    },
  }
}

fn post_comment(dir: &Path, state: &mut StubState, id: &str, api: &ApiArgs) -> u8 {
  let (Some(body), Some(login), Ok(number)) = (api.body.clone(), state.viewer.clone(), id.parse::<u64>()) else {
    return 1;
  };
  let (false, Some(comments)) = (state.comment_rejected, &mut state.comments) else {
    eprintln!("gh: Resource not accessible by integration (HTTP 403)");
    return 1;
  };
  comments.entry(number).or_default().push(CommentRecord { login, body });
  if let Err(error) = save_state(dir, state).and_then(|()| append_call(dir, &format!("comment {number}"))) {
    eprintln!("{error}");
    return 1;
  }
  0
}

fn graphql_head(pr: &PullRequestRecord) -> &str {
  pr.graphql_head_ref_oid.as_deref().unwrap_or(&pr.head_ref_oid)
}

fn handle_graphql(dir: &Path, state: &mut StubState, jq_filter: Option<&str>, api: &ApiArgs) -> u8 {
  let query = api.query.as_deref().unwrap_or("");
  let queue_enabled = state.merge_queue && !state.merge_queue_hidden;

  if query.contains("enqueuePullRequest") {
    if let Err(code) = require_jq("api graphql (enqueuePullRequest)", jq_filter, ENQUEUE_JQ) {
      return code;
    }
    let pr_id = api.pull_request_id.as_deref().unwrap_or("");
    let Ok(number) = pr_id.strip_prefix("PR_").unwrap_or("").parse::<u64>() else {
      eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {pr_id}.");
      return 1;
    };
    let Some(pr) = state.pull_requests.get_mut(&number) else {
      eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {number}.");
      return 1;
    };
    if !queue_enabled {
      eprintln!("GraphQL: Merge queue is not enabled for this branch (enqueuePullRequest)");
      return 1;
    }
    if let Some(reason) = &state.enqueue_reject {
      eprintln!("GraphQL: {reason} (enqueuePullRequest)");
      return 1;
    }
    let expected_head = api.expected_head_oid.as_deref().unwrap_or("");
    if expected_head != graphql_head(pr) {
      eprintln!("GraphQL: Head branch was modified. Review and try the merge again. (enqueuePullRequest)");
      return 1;
    }
    if pr.is_in_merge_queue {
      eprintln!("GraphQL: Pull request is already in the merge queue (enqueuePullRequest)");
      return 1;
    }
    pr.is_in_merge_queue = true;
    if let Err(error) = save_state(dir, state) {
      eprintln!("{error}");
      return 1;
    }
    if let Err(error) = append_call(dir, &format!("enqueue {pr_id} {expected_head}")) {
      eprintln!("{error}");
      return 1;
    }
    println!("QUEUED");
    return 0;
  }

  if query.contains("viewer") {
    if let Err(code) = require_jq("api graphql (viewer)", jq_filter, VIEWER_JQ) {
      return code;
    }
    let Some(login) = &state.viewer else {
      eprintln!("gh: Bad credentials (HTTP 401)");
      return 1;
    };
    println!("{login}");
    return 0;
  }

  let repo = format!("{}/{}", api.owner.as_deref().unwrap_or(""), api.name.as_deref().unwrap_or(""));
  if let Some(expected) = &state.expected_repository {
    if &repo != expected {
      eprintln!("GraphQL: Could not resolve to a Repository with the name '{repo}'. (repository)");
      return 1;
    }
  }

  if query.contains("reviewThreads") {
    if let Err(code) = require_jq("api graphql (reviewThreads)", jq_filter, THREADS_JQ) {
      return code;
    }
    let Some(total) = state.total_threads else {
      return 1;
    };
    println!("{total} {}", state.unresolved_threads);
    return 0;
  }

  if query.contains("timelineItems") {
    if let Err(code) = require_jq("api graphql (timelineItems)", jq_filter, READY_JQ) {
      return code;
    }
    println!("{}", state.ready_at.map_or_else(|| "null".to_owned(), |secs| secs.to_string()));
    return 0;
  }

  let Some(number) = api.number else {
    eprintln!("GraphQL: missing pull request number");
    return 1;
  };
  let Some(pr) = state.pull_requests.get(&number) else {
    eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {number}.");
    return 1;
  };

  if query.contains("isMergeQueueEnabled") {
    if let Err(code) = require_jq("api graphql (isMergeQueueEnabled)", jq_filter, MERGE_QUEUE_JQ) {
      return code;
    }
    println!("PR_{} {} {} {}", pr.number, queue_enabled, pr.is_in_merge_queue, graphql_head(pr));
    return 0;
  }

  if query.contains("autoMergeRequest") {
    if let Err(code) = require_jq("api graphql (autoMergeRequest)", jq_filter, AFTER_MERGE_JQ) {
      return code;
    }
    println!("{} {} {} {}", pr.state, pr.is_in_merge_queue, pr.auto_merge_enabled, graphql_head(pr));
    return 0;
  }

  eprintln!("gh のスタブが知らない GraphQL クエリ: {query}");
  1
}

fn handle_pr_merge(dir: &Path, state: &mut StubState, args: &[String]) -> u8 {
  let number_str = args.first().map(String::as_str).unwrap_or("");
  let Ok(number) = number_str.parse::<u64>() else {
    eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {number_str}.");
    return 1;
  };
  let has_auto = args.iter().any(|arg| arg == "--auto");
  let match_head = args.windows(2).find_map(|pair| (pair[0] == "--match-head-commit").then_some(pair[1].as_str()));

  let Some(pr) = state.pull_requests.get_mut(&number) else {
    eprintln!("GraphQL: Could not resolve to a PullRequest with the number of {number}.");
    return 1;
  };

  if state.merge_queue {
    if pr.is_in_merge_queue {
      eprintln!("! Pull request fraktor-io/fraktory#{number} is already queued to merge");
      return 0;
    }
    eprintln!("! The merge strategy for main is set by the merge queue");
    if has_auto && state.auto_rejected {
      eprintln!("GraphQL: Pull request is in clean status (enablePullRequestAutoMerge)");
      return 1;
    }
    if pr.merge_state_status == "CLEAN" {
      pr.is_in_merge_queue = true;
    } else {
      pr.auto_merge_enabled = true;
    }
    if let Err(error) = save_state(dir, state) {
      eprintln!("{error}");
      return 1;
    }
    return 0;
  }

  if has_auto {
    eprintln!("GraphQL: Pull request Auto merge is not allowed for this repository (enablePullRequestAutoMerge)");
    return 1;
  }
  if let Some(expected) = match_head {
    if expected != pr.head_ref_oid {
      eprintln!("GraphQL: Head branch was modified. Review and try the merge again. (mergePullRequest)");
      return 1;
    }
  }
  pr.state = "MERGED".to_owned();
  if let Err(error) = save_state(dir, state) {
    eprintln!("{error}");
    return 1;
  }
  0
}
