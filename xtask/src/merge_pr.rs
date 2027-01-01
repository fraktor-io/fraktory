//! `cargo xtask merge-pr [--dry-run] [<PR number>]`: the merge step of the TAKT workflow `fraktory-merge`.
//!
//! `scripts/takt/merge-pr.sh` calls this command and keeps its contract: standard output gets only the outcome word
//! (`SUCCESS`, `PARTIAL_SUCCESS`, `RETRY`, `FAIL`) without a newline, standard error gets the reason, and the exit
//! code is 0. A usage error exits with 2 and prints no outcome, and so does an I/O failure that the shell script
//! did not turn into an outcome (exit code 1).
//!
//! `decide` in `fraktory-tool-decision` makes every decision, and `RepositorySource::of` reads `GH_REPO` to choose
//! the repository that the queries name. This file only observes what they ask for, keeps the texts the messages
//! need, and renders the reason.

mod reviews;

use std::{
  env,
  io::{self, Write},
  process::ExitCode,
};

use fraktory_tool_decision::merge_pr::{
  checks::{Bucket, CheckState, RequiredCheck, RequiredChecks},
  decide,
  repository::{RepositoryMalformation, RepositorySource, Segment},
  AutoMerge, BotReviews, CodexReview, CommitId, Enqueue, MergeQueue, Need, Observations, Outcome, PlainMerge,
  PullRequest, Reason, Request, ReviewThreads, SkipComment, Step, MAX_CODERABBIT_WAIT_SECS,
};
use reviews::{CheckRuns, CodeRabbitRun};

use crate::command;

const USAGE: &str = "usage: scripts/takt/merge-pr.sh [--dry-run] [<PR 番号>]";

const THREADS_QUERY: &str = "
  query($owner: String!, $name: String!, $number: Int!) {
    repository(owner: $owner, name: $name) {
      pullRequest(number: $number) {
        reviewThreads(first: 100) { totalCount nodes { isResolved } }
      }
    }
  }";
const THREADS_JQ: &str =
  r#".data.repository.pullRequest.reviewThreads | "\(.totalCount) \([.nodes[] | select(.isResolved | not)] | length)""#;

const VIEWER_QUERY: &str = "{ viewer { login } }";
const VIEWER_JQ: &str = ".data.viewer.login";

const AFTER_MERGE_QUERY: &str = "
    query($owner: String!, $name: String!, $number: Int!) {
      repository(owner: $owner, name: $name) {
        pullRequest(number: $number) { state isInMergeQueue autoMergeRequest { enabledAt } headRefOid }
      }
    }";
const AFTER_MERGE_JQ: &str =
  r#".data.repository.pullRequest | "\(.state) \(.isInMergeQueue) \(.autoMergeRequest != null) \(.headRefOid)""#;

// gh pr view --json は isMergeQueueEnabled と isInMergeQueue を受け付けない（gh 2.106.0）ので、GraphQL で読む。
const MERGE_QUEUE_QUERY: &str = "
    query($owner: String!, $name: String!, $number: Int!) {
      repository(owner: $owner, name: $name) {
        pullRequest(number: $number) { id isMergeQueueEnabled isInMergeQueue headRefOid }
      }
    }";
const MERGE_QUEUE_JQ: &str =
  r#".data.repository.pullRequest | "\(.id) \(.isMergeQueueEnabled) \(.isInMergeQueue) \(.headRefOid)""#;

const ENQUEUE_MUTATION: &str = "
    mutation($pullRequestId: ID!, $expectedHeadOid: GitObjectID!) {
      enqueuePullRequest(input: { pullRequestId: $pullRequestId, expectedHeadOid: $expectedHeadOid }) {
        mergeQueueEntry { state }
      }
    }";
const ENQUEUE_JQ: &str = r#".data.enqueuePullRequest.mergeQueueEntry.state // """#;

/// Runs the command with the arguments after `merge-pr`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let Some((request, given_number)) = parse_args(args) else {
    eprintln!("{USAGE}");
    return ExitCode::from(2);
  };
  let gh_repo = env::var_os("GH_REPO").unwrap_or_default().into_encoded_bytes();
  let (repository, on_github_com) = match RepositorySource::of(&gh_repo) {
    | RepositorySource::Remote => (None, false),
    | RepositorySource::GhRepo { owner, name, on_github_com } => {
      (Some((segment_text(&gh_repo, owner), segment_text(&gh_repo, name))), on_github_com)
    },
    | RepositorySource::Malformed(malformation) => {
      let message = format!(
        "GH_REPO（{}）からリポジトリを決められない（{}）。作業ツリーの remote には落とさない",
        String::from_utf8_lossy(&gh_repo),
        describe_malformation(malformation)
      );
      return finish(&message, Outcome::Fail);
    },
  };
  let mut merge = Merge::new(given_number, repository, on_github_com);
  let mut observations = Observations::NONE;
  loop {
    match decide(request, &observations) {
      | Step::Finish(reason) => return finish(&merge.describe(reason), reason.outcome()),
      | Step::Observe(need) => {
        if let Err(error) = merge.observe(need, &mut observations) {
          eprintln!("merge: {error}");
          return ExitCode::FAILURE;
        }
      },
    }
  }
}

/// Writes the reason to standard error and the outcome word to standard output.
fn finish(message: &str, outcome: Outcome) -> ExitCode {
  eprintln!("merge: {message}");
  print!("{}", word(outcome));
  match io::stdout().flush() {
    | Ok(()) => ExitCode::SUCCESS,
    | Err(_) => ExitCode::FAILURE,
  }
}

/// Reads `[--dry-run] [<number>]` in any order. A number is digits only, and only one may be given.
fn parse_args(args: &[String]) -> Option<(Request, Option<String>)> {
  let mut dry_run = false;
  let mut number = None;
  for arg in args {
    if arg == "--dry-run" {
      dry_run = true;
    } else if arg.is_empty() || !arg.bytes().all(|byte| byte.is_ascii_digit()) || number.is_some() {
      return None;
    } else {
      number = Some(arg.clone());
    }
  }
  Some((Request { dry_run, number_given: number.is_some() }, number))
}

const fn word(outcome: Outcome) -> &'static str {
  match outcome {
    | Outcome::Success => "SUCCESS",
    | Outcome::PartialSuccess => "PARTIAL_SUCCESS",
    | Outcome::Retry => "RETRY",
    | Outcome::Fail => "FAIL",
  }
}

// RepositorySource は ASCII の文字だけの部分を返すので、文字列にしても変わらない。
fn segment_text(value: &[u8], segment: Segment) -> String {
  String::from_utf8_lossy(&value[segment.start..segment.end]).into_owned()
}

const fn describe_malformation(malformation: RepositoryMalformation) -> &'static str {
  match malformation {
    | RepositoryMalformation::SegmentCount => "/ で区切った部分が2つか3つでない",
    | RepositoryMalformation::EmptySegment => "空の部分がある",
    | RepositoryMalformation::InvalidSegment => "英数字と - _ . のほかの文字を含む部分か、. や .. の部分がある",
    | RepositoryMalformation::UnsupportedHost => "ホストが github.com でも、その下のホストでもない",
  }
}

const fn check_name(check: RequiredCheck) -> &'static str {
  match check {
    | RequiredCheck::CiGate => "Fraktory CI Gate",
  }
}

/// What the observations read, kept for the messages and for the later commands.
#[derive(Default)]
struct Merge {
  given_number: Option<String>,
  number: String,
  head: String,
  state: String,
  local_head: String,
  ci_gate_buckets: Vec<String>,
  repository: Option<(String, String)>,
  on_github_com: bool,
  code_rabbit: Option<CodeRabbitRun>,
  threads: (u64, u64),
  node_id: String,
  after_merge: String,
  merge_error: String,
}

impl Merge {
  fn new(given_number: Option<String>, repository: Option<(String, String)>, on_github_com: bool) -> Self {
    let number = given_number.clone().unwrap_or_default();
    Self { given_number, number, repository, on_github_com, ..Self::default() }
  }

  fn observe(&mut self, need: Need, observations: &mut Observations) -> Result<(), String> {
    match need {
      | Need::PullRequest => observations.pull_request = Some(self.read_pull_request()),
      | Need::LocalHead => observations.local_head = Some(self.read_local_head()?),
      | Need::RequiredChecks => observations.required_checks = Some(self.read_checks()),
      | Need::BotReviews => observations.bot_reviews = Some(self.read_bot_reviews()?),
      | Need::ReviewThreads => observations.review_threads = Some(self.count_threads()?),
      | Need::CommentCodeRabbitSkipped { head } => observations.skip_comment = Some(self.record_skip(head)),
      | Need::MergeQueue => observations.merge_queue = Some(self.read_merge_queue()?),
      | Need::Enqueue { head } => observations.enqueue = Some(self.enqueue(head)),
      | Need::AutoMerge { head } => observations.auto_merge = Some(self.merge_with_auto(head)?),
      | Need::PlainMerge { head } => observations.plain_merge = Some(self.merge_pinned(head)?),
    }
    Ok(())
  }

  fn read_pull_request(&mut self) -> PullRequest {
    let mut args = vec!["pr", "view"];
    if let Some(number) = &self.given_number {
      args.push(number);
    }
    args.extend(["--json", "number,headRefOid,state", "--jq", r#""\(.number) \(.headRefOid) \(.state)""#]);
    let output = command::stdout("gh", &args);
    if !output.success {
      return PullRequest::Unreadable;
    }
    let mut fields = output.text.split_whitespace();
    let (Some(number), Some(head), Some(state)) = (fields.next(), fields.next(), fields.next()) else {
      return PullRequest::Unreadable;
    };
    number.clone_into(&mut self.number);
    head.clone_into(&mut self.head);
    state.clone_into(&mut self.state);
    let Some(head) = parse_commit_id(head) else {
      eprintln!("merge: PR #{number} の HEAD（{head}）がコミットの SHA でない");
      return PullRequest::Unreadable;
    };
    if state == "OPEN" {
      PullRequest::Open { head }
    } else {
      PullRequest::NotOpen
    }
  }

  fn read_local_head(&mut self) -> Result<CommitId, String> {
    let output = command::stdout("git", &["rev-parse", "HEAD"]);
    if !output.success {
      return Err("手元の HEAD を読めない".to_owned());
    }
    self.local_head = output.text;
    parse_commit_id(&self.local_head)
      .ok_or_else(|| format!("手元の HEAD（{}）がコミットの SHA でない", self.local_head))
  }

  // gh pr checks は check run と commit status のどちらも、名前（status は context）ごとの最新を返す。
  // 終わっていないチェックや失敗したチェックがあると 0 以外で終わるので、終了コードは見ない。
  fn read_checks(&mut self) -> RequiredChecks {
    let output = command::stdout(
      "gh",
      &["pr", "checks", &self.number, "--json", "name,bucket", "--jq", r#".[] | "\(.bucket) \(.name)""#],
    );
    self.ci_gate_buckets = buckets_of(&output.text, check_name(RequiredCheck::CiGate));
    RequiredChecks { ci_gate: check_state(&self.ci_gate_buckets) }
  }

  // GH_REPO が無ければ、作業ツリーの remote から決める。引数のない gh repo view は GH_REPO を見ない。
  // GH_REPO がホストを名指すときは github.com で、gh pr もそこへ問い合わせる。gh api は GH_REPO のホストを見ないので、
  // 同じホストを名指す。
  fn gh_api(&self, args: &[&str]) -> command::Output {
    command::stdout("gh", &self.gh_api_args(args))
  }

  fn gh_api_args<'a>(&self, args: &[&'a str]) -> Vec<&'a str> {
    let mut args = [&["api"][..], args].concat();
    if self.on_github_com {
      args.extend(["--hostname", "github.com"]);
    }
    args
  }

  fn repository(&mut self) -> Result<(String, String), String> {
    if let Some(repository) = &self.repository {
      return Ok(repository.clone());
    }
    let output =
      command::stdout("gh", &["repo", "view", "--json", "owner,name", "--jq", r#""\(.owner.login) \(.name)""#]);
    let repository = match (output.success, output.text.split_once(' ')) {
      | (true, Some((owner, name))) => (owner.to_owned(), name.to_owned()),
      | _ => return Err("リポジトリを読めない".to_owned()),
    };
    self.repository = Some(repository.clone());
    Ok(repository)
  }

  // 読めないものは、終わっていないレビューか、始まっていない待ち時間として渡す。decide はどちらも RETRY にする。
  fn read_bot_reviews(&mut self) -> Result<BotReviews, String> {
    let (owner, name) = self.repository()?;
    let codex = self.read_comments(&owner, &name).map_or(CodexReview::Unreadable, |text| reviews::codex_review(&text));
    let check_runs = self.gh_api(&[
      &format!("repos/{owner}/{name}/commits/{}/check-runs?per_page=100&filter=all", self.head),
      "--paginate",
      "--jq",
      reviews::CHECK_RUNS_JQ,
    ]);
    let ready = self.gh_api(&[
      "graphql",
      "-f",
      &format!("owner={owner}"),
      "-f",
      &format!("name={name}"),
      "-F",
      &format!("number={}", self.number),
      "-f",
      &format!("query={}", reviews::READY_QUERY),
      "--jq",
      reviews::READY_JQ,
    ]);
    let now = reviews::now_secs();
    let CheckRuns { code_rabbit, first_ci_elapsed_secs } =
      if check_runs.success { reviews::check_runs(&check_runs.text, now) } else { CheckRuns::default() };
    let ready_elapsed_secs = if ready.success { reviews::elapsed_secs(&ready.text, now) } else { None };
    let observed = BotReviews {
      codex,
      code_rabbit: code_rabbit.as_ref().map(|run| run.check),
      ready_elapsed_secs,
      first_ci_elapsed_secs,
    };
    self.code_rabbit = code_rabbit;
    eprintln!("merge: PR #{} のレビュー: {}", self.number, self.describe_reviews(&observed));
    Ok(observed)
  }

  fn read_comments(&self, owner: &str, name: &str) -> Option<String> {
    let comments = self.gh_api(&[
      &format!("repos/{owner}/{name}/issues/{}/comments?per_page=100", self.number),
      "--paginate",
      "--jq",
      reviews::COMMENTS_JQ,
    ]);
    comments.success.then_some(comments.text)
  }

  // 同じ HEAD について自分が残したコメントがあれば、足さない。目印は誰でも書けるので、投稿者が自分のものだけを数える。
  fn record_skip(&mut self, head: CommitId) -> SkipComment {
    match self.post_skip_comment(&format_commit_id(head)) {
      | Ok(()) => SkipComment::Recorded,
      | Err(error) => {
        self.merge_error = error;
        SkipComment::Failed
      },
    }
  }

  fn post_skip_comment(&mut self, head: &str) -> Result<(), String> {
    let (owner, name) = self.repository()?;
    let viewer = self.gh_api(&["graphql", "-f", &format!("query={VIEWER_QUERY}"), "--jq", VIEWER_JQ]);
    if !viewer.success || viewer.text.is_empty() {
      return Err("自分のログインを読めない".to_owned());
    }
    let marker = format!("<!-- merge-pr-coderabbit-skipped:v1 head={head} -->");
    let posted = self
      .read_comments(&owner, &name)
      .and_then(|comments| reviews::has_comment(&comments, &viewer.text, &marker))
      .ok_or("PR のコメントを読めない")?;
    if posted {
      return Ok(());
    }
    let body = format!(
      "{marker}
CodeRabbit は、HEAD `{head}` のレビューを終えていません。

- CodeRabbit のチェック: {}
- 待ち時間: 15 分（{MAX_CODERABBIT_WAIT_SECS} 秒）が経過

CodeRabbit のレビューなしでマージへ進みます。`Fraktory CI Gate` の成功、この HEAD に対する Codex のレビューの完了、未解決のレビュースレッドが 0 件であることは確かめました。",
      self.describe_code_rabbit()
    );
    let output = command::separate(
      "gh",
      &self.gh_api_args(&[
        &format!("repos/{owner}/{name}/issues/{}/comments", self.number),
        "--method",
        "POST",
        "-f",
        &format!("body={body}"),
        "--silent",
      ]),
    );
    if output.success {
      Ok(())
    } else {
      Err(one_line(&output.error))
    }
  }

  fn describe_code_rabbit(&self) -> String {
    self.code_rabbit.as_ref().map_or_else(|| "チェックなし".to_owned(), CodeRabbitRun::describe)
  }

  fn describe_reviews(&self, reviews: &BotReviews) -> String {
    let codex = match reviews.codex {
      | CodexReview::Absent => "状態のコメントがない".to_owned(),
      | CodexReview::Unreadable => "状態を読めない".to_owned(),
      | CodexReview::NotFinished => "終わっていない".to_owned(),
      | CodexReview::Completed { commit } => format!("{} のレビューを完了", format_commit_id(commit)),
    };
    let secs = |secs: Option<u64>| secs.map_or_else(|| "不明".to_owned(), |secs| format!("{secs} 秒"));
    format!(
      "Codex: {codex}。CodeRabbit: {}。経過: Ready から {}、最初の CI から {}、CodeRabbit のチェックから {}",
      self.describe_code_rabbit(),
      secs(reviews.ready_elapsed_secs),
      secs(reviews.first_ci_elapsed_secs),
      secs(reviews.code_rabbit.map(|check| check.elapsed_secs)),
    )
  }

  fn count_threads(&mut self) -> Result<ReviewThreads, String> {
    let (owner, name) = self.repository()?;
    let output = self.gh_api(&[
      "graphql",
      "-f",
      &format!("owner={owner}"),
      "-f",
      &format!("name={name}"),
      "-F",
      &format!("number={}", self.number),
      "-f",
      &format!("query={THREADS_QUERY}"),
      "--jq",
      THREADS_JQ,
    ]);
    let counts =
      output.text.split_once(' ').and_then(|(total, unresolved)| Some((total.parse().ok()?, unresolved.parse().ok()?)));
    let (true, Some((total, unresolved))) = (output.success, counts) else {
      return Err(format!("PR #{} のレビュースレッドを読めない", self.number));
    };
    self.threads = (total, unresolved);
    Ok(ReviewThreads { total, unresolved })
  }

  fn read_merge_queue(&mut self) -> Result<MergeQueue, String> {
    let (owner, name) = self.repository()?;
    let output = self.gh_api(&[
      "graphql",
      "-f",
      &format!("owner={owner}"),
      "-f",
      &format!("name={name}"),
      "-F",
      &format!("number={}", self.number),
      "-f",
      &format!("query={MERGE_QUEUE_QUERY}"),
      "--jq",
      MERGE_QUEUE_JQ,
    ]);
    let mut fields = output.text.split_whitespace();
    let (true, Some(node_id), Some(enabled), Some(in_queue), Some(head)) =
      (output.success, fields.next(), fields.next(), fields.next(), fields.next())
    else {
      return Ok(MergeQueue::Unreadable);
    };
    node_id.clone_into(&mut self.node_id);
    // キューにあっても、HEAD が読んだものと違えば、確かめた版がキューにあるとは言えない。GitHub は新しいコミットが
    // 来た PR をキューから外すので、HEAD が同じならキューにあるのは確かめた版である。違うときは、HEAD に固定した
    // enqueuePullRequest を GitHub が拒む。
    let in_queue = if head == self.head { in_queue } else { "false" };
    Ok(match (enabled, in_queue) {
      | (_, "true") => MergeQueue::Queued,
      | ("true", "false") => MergeQueue::Required,
      | ("false", "false") => MergeQueue::NotRequired,
      | _ => MergeQueue::Unreadable,
    })
  }

  // decide が求めた HEAD をそのまま expectedHeadOid に渡す（decide はそれが読んだ PR の HEAD だと証明されている）。
  // キューに入ったかは、応答のキューの項目と、その後の PR の状態で確かめる。拒まれても、すでにキューにあれば入っている。
  fn enqueue(&mut self, head: CommitId) -> Enqueue {
    let head = format_commit_id(head);
    let output = command::separate(
      "gh",
      &self.gh_api_args(&[
        "graphql",
        "-f",
        &format!("pullRequestId={}", self.node_id),
        "-f",
        &format!("expectedHeadOid={head}"),
        "-f",
        &format!("query={ENQUEUE_MUTATION}"),
        "--jq",
        ENQUEUE_JQ,
      ]),
    );
    if output.success && !output.text.is_empty() {
      return Enqueue::Queued;
    }
    if !output.success {
      self.merge_error = one_line(&output.error);
    }
    let (_, in_queue, _) = self.read_after_merge();
    if !output.success && self.after_merge.is_empty() {
      self.merge_error.push_str("（その後の PR の状態も読めず、キューに入ったかは分からない）");
    }
    match (in_queue, output.success) {
      | (true, _) => Enqueue::Queued,
      | (false, false) => Enqueue::Rejected,
      | (false, true) => Enqueue::Unconfirmed,
    }
  }

  // decide が求めた HEAD をそのまま --match-head-commit に渡す（decide はそれが読んだ PR の HEAD だと証明されている）。
  fn merge_with_auto(&mut self, head: CommitId) -> Result<AutoMerge, String> {
    let head = format_commit_id(head);
    let output =
      command::combined("gh", &["pr", "merge", &self.number, "--auto", "--rebase", "--match-head-commit", &head]);
    if !output.success {
      eprintln!("merge: --auto は使えない: {}", one_line(&output.text));
      return Ok(AutoMerge::Rejected);
    }
    let (merged, in_queue, auto_merge_enabled) = self.read_after_merge();
    if self.after_merge.is_empty() {
      return Err(format!("PR #{} の --auto の後の状態を読めない", self.number));
    }
    Ok(AutoMerge::Accepted { merged, in_queue, auto_merge_enabled })
  }

  // マージキューを持つ base では、gh pr merge が PR をキューに入れることがある（#65）。拒まれても、キューにあれば
  // 入っている。
  fn merge_pinned(&mut self, head: CommitId) -> Result<PlainMerge, String> {
    let head = format_commit_id(head);
    let output = command::combined("gh", &["pr", "merge", &self.number, "--rebase", "--match-head-commit", &head]);
    if !output.success {
      self.merge_error = one_line(&output.text);
    }
    let (merged, in_queue, _) = self.read_after_merge();
    if output.success && self.after_merge.is_empty() {
      return Err(format!("PR #{} のマージの後の状態を読めない", self.number));
    }
    // MERGED は、HEAD に固定したマージの呼び出しが通ったときだけ数える。呼び出しが拒まれた後の MERGED は、別の誰かが
    // 別の版をマージしたものかもしれない。
    Ok(match (output.success, merged, in_queue) {
      | (true, true, _) => PlainMerge::Merged,
      | (_, false, true) => PlainMerge::Queued,
      | (false, _, _) => PlainMerge::Rejected,
      | (true, false, false) => PlainMerge::Unconfirmed,
    })
  }

  /// Reads whether the pull request is merged, is in the merge queue at the head that was read, and has auto-merge.
  /// A failed read leaves `after_merge` empty and reads as none of them.
  fn read_after_merge(&mut self) -> (bool, bool, bool) {
    self.after_merge.clear();
    let Ok((owner, name)) = self.repository() else {
      return (false, false, false);
    };
    let after = self.gh_api(&[
      "graphql",
      "-f",
      &format!("owner={owner}"),
      "-f",
      &format!("name={name}"),
      "-F",
      &format!("number={}", self.number),
      "-f",
      &format!("query={AFTER_MERGE_QUERY}"),
      "--jq",
      AFTER_MERGE_JQ,
    ]);
    if !after.success {
      return (false, false, false);
    }
    self.after_merge = after.text;
    let mut fields = self.after_merge.split_whitespace();
    let (merged, in_queue, auto_merge) = (fields.next(), fields.next(), fields.next());
    let same_head = fields.next() == Some(self.head.as_str());
    (merged == Some("MERGED"), in_queue == Some("true") && same_head, auto_merge == Some("true"))
  }

  fn describe(&self, reason: Reason) -> String {
    let n = &self.number;
    let head = &self.head;
    match reason {
      | Reason::PullRequestUnreadable => match &self.given_number {
        | Some(number) => format!("PR #{number} を読めない"),
        | None => "PR を読めない".to_owned(),
      },
      | Reason::PullRequestNotOpen => format!("PR #{n} は {} で、マージできない", self.state),
      | Reason::HeadMismatch => format!("PR #{n} の HEAD（{head}）が手元の HEAD（{}）と食い違う", self.local_head),
      | Reason::CheckNotFinished(check) => {
        format!("PR #{n} の必須のチェック「{}」がまだ終わっていない", check_name(check))
      },
      | Reason::CheckFailed(check) => {
        let buckets = match check {
          | RequiredCheck::CiGate => &self.ci_gate_buckets,
        };
        format!("PR #{n} の必須のチェック「{}」が通っていない（{}）", check_name(check), buckets.join(","))
      },
      | Reason::CodexReviewAbsent => format!("PR #{n} に Codex のレビューの状態のコメントがまだ無い"),
      | Reason::CodexReviewUnreadable => format!("PR #{n} の Codex のレビューの状態を読めない"),
      | Reason::CodexReviewNotFinished => format!("PR #{n} の Codex のレビューがまだ終わっていない"),
      | Reason::CodexReviewOutdated => {
        format!("PR #{n} の Codex のレビューが、今の HEAD（{head}）についてまだ終わっていない")
      },
      | Reason::CodeRabbitReviewNotFinished => format!(
        "PR #{n} の CodeRabbit のレビューがまだ終わっておらず、待ち時間が {MAX_CODERABBIT_WAIT_SECS} 秒に達していない"
      ),
      | Reason::TooManyReviewThreads => {
        format!("PR #{n} のレビュースレッドが {} 件あり、すべてを確かめられない", self.threads.0)
      },
      | Reason::UnresolvedReviewThreads => format!("PR #{n} に未解決のレビュースレッドが {} 件ある", self.threads.1),
      | Reason::DryRunPassed => {
        let skips = !self.code_rabbit.as_ref().is_some_and(|run| run.check.review_completed());
        let code_rabbit = if skips {
          "マージするなら、CodeRabbit のレビューを飛ばすことをコメントに残す。"
        } else {
          ""
        };
        format!(
          "PR #{n} は必須のチェックとレビューの確認が通り、未解決のレビュースレッドがない。{code_rabbit}--dry-run のためマージしない（HEAD {head}）"
        )
      },
      | Reason::SkipCommentFailed => {
        format!("PR #{n} に CodeRabbit のレビューを飛ばすことを残せない: {}", self.merge_error)
      },
      | Reason::MergeQueueUnreadable => format!("PR #{n} のマージキューの状態を読めない"),
      | Reason::AlreadyInMergeQueue => format!("PR #{n} はすでにマージキューにある（HEAD {head}）"),
      | Reason::EnqueueRejected => format!("PR #{n} をマージキューに入れられない: {}", self.merge_error),
      | Reason::EnqueueUnconfirmed => {
        format!("PR #{n} をマージキューに入れる要求は通ったが、キューに無い（{}）", self.after_merge)
      },
      | Reason::MergedByAutoMerge => format!("PR #{n} をマージした（--auto、HEAD {head}）"),
      | Reason::AddedToMergeQueue => format!("PR #{n} をマージキューに入れた（HEAD {head}）"),
      | Reason::AutoMergeEnabled => format!("PR #{n} に自動マージを設定した（HEAD {head}）"),
      | Reason::AutoMergeUnconfirmed => {
        format!("gh pr merge --auto は成功したが、マージも自動マージもキューも確かめられない（{}）", self.after_merge)
      },
      | Reason::MergeRejected => format!("PR #{n} のマージを拒否された: {}", self.merge_error),
      | Reason::MergeUnconfirmed => format!("PR #{n} のマージを実行したが、MERGED になっていない"),
      | Reason::Merged => format!("PR #{n} を HEAD {head} に固定してマージした"),
    }
  }
}

/// The non-empty lines of a command's output joined into one line. `gh pr merge` writes a warning line before the
/// error on a base with a merge queue (#65).
fn one_line(text: &str) -> String {
  text.lines().map(str::trim).filter(|line| !line.is_empty()).collect::<Vec<_>>().join(" / ")
}

/// The buckets reported under the check name, from lines of `<bucket> <name>`.
fn buckets_of(lines: &str, name: &str) -> Vec<String> {
  lines
    .lines()
    .filter_map(|line| line.split_once(' '))
    .filter(|(_, check)| *check == name)
    .map(|(bucket, _)| bucket.to_owned())
    .collect()
}

fn check_state(buckets: &[String]) -> CheckState {
  let buckets: Vec<Bucket> = buckets
    .iter()
    .map(|bucket| match bucket.as_str() {
      | "pass" => Bucket::Pass,
      | "pending" => Bucket::Pending,
      | _ => Bucket::Other,
    })
    .collect();
  CheckState::of(&buckets)
}

/// Reads a SHA-1 object name written as 40 hexadecimal digits.
pub(crate) fn parse_commit_id(text: &str) -> Option<CommitId> {
  let digits = text.as_bytes();
  if digits.len() != 40 || !digits.iter().all(u8::is_ascii_hexdigit) {
    return None;
  }
  let mut bytes = [0_u8; 20];
  let (pairs, _) = digits.as_chunks::<2>();
  for (byte, pair) in bytes.iter_mut().zip(pairs) {
    *byte = u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok()?;
  }
  Some(CommitId(bytes))
}

pub(crate) fn format_commit_id(id: CommitId) -> String {
  id.0.iter().map(|byte| format!("{byte:02x}")).collect()
}
