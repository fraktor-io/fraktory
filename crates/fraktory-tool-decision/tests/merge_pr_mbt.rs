//! Checks the rules of the reference model `models/tooling/merge_pr.qnt` against the merge decision.
//!
//! - The path of the decision from the observed answers: `decide`, `Reason::outcome`

use std::fmt;

use fraktory_tool_decision::merge_pr::{
  checks::{CheckRunConclusion, CheckRunStatus, CheckState, RequiredCheck, RequiredChecks},
  decide, AutoMerge, BotReviews, CodeRabbitCheck, CodexReview, CommitId, Enqueue, MergeQueue, Need, Observations,
  Outcome, PlainMerge, PullRequest, Reason, Request, ReviewThreads, SkipComment, Step,
};
use quint_connect::{quint_run, switch, Driver, Result, State, Step as QuintStep};
use serde::Deserialize;

// Quint Connect は状態を {:#?} で表示し、変異検査は差分の削除行から項目名を読むので、列を項目名と同じ行に残す。
#[derive(Clone, Default, Deserialize, PartialEq, Eq)]
#[serde(transparent)]
struct Needs(Vec<String>);

impl fmt::Debug for Needs {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    write!(f, "{:?}", self.0)
  }
}

/// `mutate-model` reports the first differing field in declaration order.
#[derive(Debug, Deserialize, PartialEq, Eq)]
struct MergePrState {
  needs: Needs,
  pinned_head: String,
  reason: String,
  outcome: String,
}

#[derive(Default)]
struct MergePrDriver {
  needs: Needs,
  pinned_head: String,
  reason: String,
  outcome: String,
}

impl State<MergePrDriver> for MergePrState {
  fn from_driver(driver: &MergePrDriver) -> Result<Self> {
    Ok(Self {
      needs: driver.needs.clone(),
      pinned_head: driver.pinned_head.clone(),
      reason: driver.reason.clone(),
      outcome: driver.outcome.clone(),
    })
  }
}

/// The answers that the model picked for one merge, spelled as the model spells them.
struct Picked {
  pull_request: String,
  pr_head: String,
  local_head: String,
  ci_gate: String,
  codex: String,
  codex_commit: String,
  cr_status: String,
  cr_conclusion: String,
  ready_secs: i64,
  first_ci_secs: i64,
  cr_secs: i64,
  threads_total: i64,
  threads_unresolved: i64,
  skip_comment: String,
  merge_queue: String,
  enqueue: String,
  auto_merge: String,
  auto_merged: bool,
  auto_in_queue: bool,
  auto_enabled: bool,
  plain_merge: String,
}

// mutate-model の照合器は、エラーの文の目印 `driver parse failed: action=<action>` で、driver の変換の失敗（項目 parse）と
// action を見分ける。
fn unknown(action: &str, what: &str, text: &str) -> anyhow::Error {
  anyhow::anyhow!("driver parse failed: action={action} unknown {what} {text:?}")
}

/// The two commits of the model differ only in the last byte, so that a comparison of the first bytes is not enough.
fn commit(text: &str) -> Result<CommitId> {
  let mut id = CommitId([0xaa; 20]);
  match text {
    | "a" => {},
    | "b" => id.0[19] = 0xab,
    | other => return Err(unknown("runMerge", "commit", other)),
  }
  Ok(id)
}

fn commit_name(id: CommitId) -> Result<String> {
  for name in ["a", "b"] {
    if commit(name)? == id {
      return Ok(name.to_owned());
    }
  }
  Err(anyhow::anyhow!("decide pinned a commit that was not read: {id:?}"))
}

fn check_state(text: &str) -> Result<CheckState> {
  Ok(match text {
    | "NotFinished" => CheckState::NotFinished,
    | "Failed" => CheckState::Failed,
    | "Passed" => CheckState::Passed,
    | other => return Err(unknown("runMerge", "check state", other)),
  })
}

fn bot_reviews(p: &Picked) -> Result<BotReviews> {
  let codex = match p.codex.as_str() {
    | "Absent" => CodexReview::Absent,
    | "Unreadable" => CodexReview::Unreadable,
    | "NotFinished" => CodexReview::NotFinished,
    | "Completed" => CodexReview::Completed { commit: commit(&p.codex_commit)? },
    | other => return Err(unknown("runMerge", "codex review", other)),
  };
  let status = match p.cr_status.as_str() {
    | "Absent" => None,
    | "Completed" => Some(CheckRunStatus::Completed),
    | "Other" => Some(CheckRunStatus::Other),
    | other => return Err(unknown("runMerge", "check run status", other)),
  };
  let conclusion = match p.cr_conclusion.as_str() {
    | "Success" => CheckRunConclusion::Success,
    | "Neutral" => CheckRunConclusion::Neutral,
    | "Skipped" => CheckRunConclusion::Skipped,
    | "Other" => CheckRunConclusion::Other,
    | other => return Err(unknown("runMerge", "check run conclusion", other)),
  };
  let elapsed_secs = u64::try_from(p.cr_secs)?;
  Ok(BotReviews {
    codex,
    code_rabbit: status.map(|status| CodeRabbitCheck { status, conclusion, elapsed_secs }),
    // モデルの負の秒数は、時刻を読めないこと。
    ready_elapsed_secs: u64::try_from(p.ready_secs).ok(),
    first_ci_elapsed_secs: u64::try_from(p.first_ci_secs).ok(),
  })
}

/// The observations that answer every need of the decision.
fn answers(p: &Picked) -> Result<Observations> {
  let head = commit(&p.pr_head)?;
  Ok(Observations {
    pull_request: Some(match p.pull_request.as_str() {
      | "Unreadable" => PullRequest::Unreadable,
      | "NotOpen" => PullRequest::NotOpen,
      | "Open" => PullRequest::Open { head },
      | other => return Err(unknown("runMerge", "pull request", other)),
    }),
    local_head: Some(commit(&p.local_head)?),
    required_checks: Some(RequiredChecks { ci_gate: check_state(&p.ci_gate)? }),
    bot_reviews: Some(bot_reviews(p)?),
    review_threads: Some(ReviewThreads {
      total: u64::try_from(p.threads_total)?,
      unresolved: u64::try_from(p.threads_unresolved)?,
    }),
    skip_comment: Some(match p.skip_comment.as_str() {
      | "Recorded" => SkipComment::Recorded,
      | "Failed" => SkipComment::Failed,
      | other => return Err(unknown("runMerge", "skip comment", other)),
    }),
    merge_queue: Some(match p.merge_queue.as_str() {
      | "Unreadable" => MergeQueue::Unreadable,
      | "NotRequired" => MergeQueue::NotRequired,
      | "Required" => MergeQueue::Required,
      | "Queued" => MergeQueue::Queued,
      | other => return Err(unknown("runMerge", "merge queue", other)),
    }),
    enqueue: Some(match p.enqueue.as_str() {
      | "Queued" => Enqueue::Queued,
      | "Rejected" => Enqueue::Rejected,
      | "Unconfirmed" => Enqueue::Unconfirmed,
      | other => return Err(unknown("runMerge", "enqueue", other)),
    }),
    auto_merge: Some(match p.auto_merge.as_str() {
      | "Rejected" => AutoMerge::Rejected,
      | "Accepted" => {
        AutoMerge::Accepted { merged: p.auto_merged, in_queue: p.auto_in_queue, auto_merge_enabled: p.auto_enabled }
      },
      | other => return Err(unknown("runMerge", "auto merge", other)),
    }),
    plain_merge: Some(match p.plain_merge.as_str() {
      | "Rejected" => PlainMerge::Rejected,
      | "Unconfirmed" => PlainMerge::Unconfirmed,
      | "Merged" => PlainMerge::Merged,
      | "Queued" => PlainMerge::Queued,
      | other => return Err(unknown("runMerge", "plain merge", other)),
    }),
  })
}

const fn need_name(need: Need) -> &'static str {
  match need {
    | Need::PullRequest => "PullRequest",
    | Need::LocalHead => "LocalHead",
    | Need::RequiredChecks => "RequiredChecks",
    | Need::BotReviews => "BotReviews",
    | Need::ReviewThreads => "ReviewThreads",
    | Need::CommentCodeRabbitSkipped { .. } => "CommentCodeRabbitSkipped",
    | Need::MergeQueue => "MergeQueue",
    | Need::Enqueue { .. } => "Enqueue",
    | Need::AutoMerge { .. } => "AutoMerge",
    | Need::PlainMerge { .. } => "PlainMerge",
  }
}

const fn check_name(check: RequiredCheck) -> &'static str {
  match check {
    | RequiredCheck::CiGate => "CiGate",
  }
}

fn reason_name(reason: Reason) -> String {
  let name = match reason {
    | Reason::CheckNotFinished(check) => return format!("CheckNotFinished({})", check_name(check)),
    | Reason::CheckFailed(check) => return format!("CheckFailed({})", check_name(check)),
    | Reason::PullRequestUnreadable => "PullRequestUnreadable",
    | Reason::PullRequestNotOpen => "PullRequestNotOpen",
    | Reason::HeadMismatch => "HeadMismatch",
    | Reason::CodexReviewAbsent => "CodexReviewAbsent",
    | Reason::CodexReviewUnreadable => "CodexReviewUnreadable",
    | Reason::CodexReviewNotFinished => "CodexReviewNotFinished",
    | Reason::CodexReviewOutdated => "CodexReviewOutdated",
    | Reason::CodeRabbitReviewNotFinished => "CodeRabbitReviewNotFinished",
    | Reason::TooManyReviewThreads => "TooManyReviewThreads",
    | Reason::UnresolvedReviewThreads => "UnresolvedReviewThreads",
    | Reason::DryRunPassed => "DryRunPassed",
    | Reason::SkipCommentFailed => "SkipCommentFailed",
    | Reason::MergeQueueUnreadable => "MergeQueueUnreadable",
    | Reason::AlreadyInMergeQueue => "AlreadyInMergeQueue",
    | Reason::EnqueueRejected => "EnqueueRejected",
    | Reason::EnqueueUnconfirmed => "EnqueueUnconfirmed",
    | Reason::MergedByAutoMerge => "MergedByAutoMerge",
    | Reason::AddedToMergeQueue => "AddedToMergeQueue",
    | Reason::AutoMergeEnabled => "AutoMergeEnabled",
    | Reason::AutoMergeUnconfirmed => "AutoMergeUnconfirmed",
    | Reason::MergeRejected => "MergeRejected",
    | Reason::MergeUnconfirmed => "MergeUnconfirmed",
    | Reason::Merged => "Merged",
  };
  name.to_owned()
}

const fn outcome_word(outcome: Outcome) -> &'static str {
  match outcome {
    | Outcome::Success => "SUCCESS",
    | Outcome::PartialSuccess => "PARTIAL_SUCCESS",
    | Outcome::Retry => "RETRY",
    | Outcome::Fail => "FAIL",
  }
}

impl MergePrDriver {
  /// Runs [`decide`] to its end, answering each need from the picked answers, as the xtask answers it from GitHub.
  fn run_merge(&mut self, request: Request, picked: &Picked) -> Result {
    let answers = answers(picked)?;
    let mut observations = Observations::NONE;
    self.needs.0.clear();
    self.pinned_head.clear();
    // 観測の項目は10個なので、それより多く求められたら判断が止まっていない。
    for _ in 0..=10 {
      match decide(request, &observations) {
        | Step::Finish(reason) => {
          self.reason = reason_name(reason);
          self.outcome = outcome_word(reason.outcome()).to_owned();
          return Ok(());
        },
        | Step::Observe(need) => {
          self.needs.0.push(need_name(need).to_owned());
          match need {
            | Need::PullRequest => observations.pull_request = answers.pull_request,
            | Need::LocalHead => observations.local_head = answers.local_head,
            | Need::RequiredChecks => observations.required_checks = answers.required_checks,
            | Need::BotReviews => observations.bot_reviews = answers.bot_reviews,
            | Need::ReviewThreads => observations.review_threads = answers.review_threads,
            | Need::CommentCodeRabbitSkipped { head } => {
              // 飛ばしたことを残す相手も、読んだ PR の HEAD である。
              if commit_name(head)? != picked.pr_head {
                return Err(anyhow::anyhow!("decide comments on a head that was not read: {head:?}"));
              }
              observations.skip_comment = answers.skip_comment;
            },
            | Need::MergeQueue => observations.merge_queue = answers.merge_queue,
            | Need::Enqueue { head } => {
              self.pinned_head = commit_name(head)?;
              observations.enqueue = answers.enqueue;
            },
            | Need::AutoMerge { head } => {
              self.pinned_head = commit_name(head)?;
              observations.auto_merge = answers.auto_merge;
            },
            | Need::PlainMerge { head } => {
              self.pinned_head = commit_name(head)?;
              observations.plain_merge = answers.plain_merge;
            },
          }
        },
      }
    }
    Err(anyhow::anyhow!("decide did not finish: {:?}", self.needs))
  }
}

impl Driver for MergePrDriver {
  type State = MergePrState;

  fn step(&mut self, step: &QuintStep) -> Result {
    switch!(step {
      init => *self = Self::default(),
      runMerge(
        focus: String,
        dry_run: bool,
        number_given: bool,
        pull_request: String,
        pr_head: String,
        local_head: String,
        ci_gate: String,
        codex: String,
        codex_commit: String,
        cr_status: String,
        cr_conclusion: String,
        ready_secs: i64,
        first_ci_secs: i64,
        cr_secs: i64,
        threads_total: i64,
        threads_unresolved: i64,
        skip_comment: String,
        merge_queue: String,
        enqueue: String,
        auto_merge: String,
        auto_merged: bool,
        auto_in_queue: bool,
        auto_enabled: bool,
        plain_merge: String
      ) => {
        let picked = Picked {
          pull_request,
          pr_head,
          local_head,
          ci_gate,
          codex,
          codex_commit,
          cr_status,
          cr_conclusion,
          ready_secs,
          first_ci_secs,
          cr_secs,
          threads_total,
          threads_unresolved,
          skip_comment,
          merge_queue,
          enqueue,
          auto_merge,
          auto_merged,
          auto_in_queue,
          auto_enabled,
          plain_merge,
        };
        // focus は答えを選ぶ集合を絞るだけで、選んだ答えはほかの引数にある。
        let _ = focus;
        self.run_merge(Request { dry_run, number_given }, &picked)?;
      },
    })
  }
}

#[quint_run(spec = "../../models/tooling/merge_pr.qnt", max_samples = 32, max_steps = 16, seed = "42")]
fn merge_pr_matches_model() -> impl Driver {
  MergePrDriver::default()
}

// 週1回の検査で、種をランダムにして多くの操作列を照合する。種は QUINT_SEED で固定できる。
#[quint_run(spec = "../../models/tooling/merge_pr.qnt", max_samples = 200, max_steps = 32)]
#[ignore = "週1回の検査（mise run test-model-random）で実行する"]
fn merge_pr_matches_model_with_random_seed() -> impl Driver {
  MergePrDriver::default()
}

#[test]
fn a_difference_in_needs_names_the_field() {
  use fraktory_tool_decision::mutate_model::{ItemAt, MismatchAt};

  let driver =
    MergePrDriver { needs: Needs(["PullRequest", "RequiredChecks"].map(String::from).into()), ..Default::default() };
  let state = MergePrState::from_driver(&driver).unwrap();
  let display = format!("{state:#?}");
  let line = display.lines().find(|line| line.trim_start().starts_with("needs:")).unwrap();
  let output = format!("Action taken: runMerge\nSpecification and implementation states diverge\n-{line}\n");
  let Some(MismatchAt { item: ItemAt::Field(span), .. }) = MismatchAt::read(output.as_bytes()) else {
    panic!("{output}");
  };
  assert_eq!(&output[span.range()], "needs");
  assert!(line.contains(r#"["PullRequest", "RequiredChecks"]"#), "{line}");
}
