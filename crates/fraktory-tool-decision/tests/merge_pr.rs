//! Tests of the merge decision. The property tests state the same properties as the Lean proofs in
//! `verification/lean/FraktoryVerification/Tooling/MergePr.lean`, so that a broken decision fails both.

use fraktory_tool_decision::merge_pr::{
  checks::{Bucket, CheckRunConclusion, CheckRunStatus, CheckState, RequiredCheck, RequiredChecks},
  decide, AutoMerge, BotReviews, CodeRabbitCheck, CodexReview, CommitId, Enqueue, MergeQueue, Need, Observations,
  Outcome, PlainMerge, PullRequest, Reason, Request, ReviewThreads, SkipComment, Step, MAX_CODERABBIT_WAIT_SECS,
  MAX_REVIEW_THREADS,
};
use proptest::{option, prelude::*};

const HEAD: CommitId = CommitId([7; 20]);

/// Commit ids that are equal, differ in every byte, or differ only in the first or the last byte.
fn commit_id() -> impl Strategy<Value = CommitId> {
  let mut first = HEAD;
  first.0[0] = 8;
  let mut last = HEAD;
  last.0[19] = 8;
  prop_oneof![Just(HEAD), Just(CommitId([0; 20])), Just(first), Just(last), any::<[u8; 20]>().prop_map(CommitId)]
}

fn check_state() -> impl Strategy<Value = CheckState> {
  prop_oneof![Just(CheckState::NotFinished), Just(CheckState::Failed), Just(CheckState::Passed)]
}

fn small_count() -> impl Strategy<Value = u64> {
  prop_oneof![0..=3_u64, 98..=102_u64, Just(u64::MAX)]
}

fn codex_review() -> impl Strategy<Value = CodexReview> {
  prop_oneof![
    Just(CodexReview::Absent),
    Just(CodexReview::Unreadable),
    Just(CodexReview::NotFinished),
    commit_id().prop_map(|commit| CodexReview::Completed { commit }),
  ]
}

fn wait_secs() -> impl Strategy<Value = u64> {
  prop_oneof![Just(0), 898..=901_u64, Just(u64::MAX)]
}

fn code_rabbit_check() -> impl Strategy<Value = CodeRabbitCheck> {
  (
    prop_oneof![Just(CheckRunStatus::Completed), Just(CheckRunStatus::Other)],
    prop_oneof![
      Just(CheckRunConclusion::Success),
      Just(CheckRunConclusion::Neutral),
      Just(CheckRunConclusion::Skipped),
      Just(CheckRunConclusion::Other),
    ],
    wait_secs(),
  )
    .prop_map(|(status, conclusion, elapsed_secs)| CodeRabbitCheck { status, conclusion, elapsed_secs })
}

fn bot_reviews() -> BoxedStrategy<BotReviews> {
  (codex_review(), option::of(code_rabbit_check()), option::of(wait_secs()), option::of(wait_secs()))
    .prop_map(|(codex, code_rabbit, ready_elapsed_secs, first_ci_elapsed_secs)| BotReviews {
      codex,
      code_rabbit,
      ready_elapsed_secs,
      first_ci_elapsed_secs,
    })
    .boxed()
}

/// Codex reviewed the head, and `CodeRabbit` did not finish but the pull request waited long enough for it.
fn skipped_reviews() -> BoxedStrategy<BotReviews> {
  let waited = || prop_oneof![Just(MAX_CODERABBIT_WAIT_SECS), Just(u64::MAX)];
  (option::of(code_rabbit_check()), waited(), waited(), waited())
    .prop_map(|(code_rabbit, ready, first_ci, check)| BotReviews {
      code_rabbit: code_rabbit.map(|run| CodeRabbitCheck { elapsed_secs: check, ..run }),
      ready_elapsed_secs: Some(ready),
      first_ci_elapsed_secs: Some(first_ci),
      ..REVIEWED
    })
    .boxed()
}

fn skip_comment() -> impl Strategy<Value = SkipComment> {
  prop_oneof![Just(SkipComment::Recorded), Just(SkipComment::Failed)]
}

fn auto_merge() -> impl Strategy<Value = AutoMerge> {
  prop_oneof![
    Just(AutoMerge::Rejected),
    (any::<bool>(), any::<bool>(), any::<bool>()).prop_map(|(merged, in_queue, auto_merge_enabled)| {
      AutoMerge::Accepted { merged, in_queue, auto_merge_enabled }
    }),
  ]
}

fn plain_merge() -> impl Strategy<Value = PlainMerge> {
  prop_oneof![
    Just(PlainMerge::Rejected),
    Just(PlainMerge::Unconfirmed),
    Just(PlainMerge::Merged),
    Just(PlainMerge::Queued)
  ]
}

fn merge_queue() -> impl Strategy<Value = MergeQueue> {
  prop_oneof![
    Just(MergeQueue::Unreadable),
    Just(MergeQueue::NotRequired),
    Just(MergeQueue::Required),
    Just(MergeQueue::Queued)
  ]
}

fn enqueue() -> impl Strategy<Value = Enqueue> {
  prop_oneof![Just(Enqueue::Queued), Just(Enqueue::Rejected), Just(Enqueue::Unconfirmed)]
}

fn request() -> impl Strategy<Value = Request> {
  (any::<bool>(), any::<bool>()).prop_map(|(dry_run, number_given)| Request { dry_run, number_given })
}

/// Any observations, with each field independently observed or not. Most generated cases stop early, so
/// `passing_observations` covers the later checks.
fn observations() -> impl Strategy<Value = Observations> {
  (
    option::of(prop_oneof![
      Just(PullRequest::Unreadable),
      commit_id().prop_map(|head| PullRequest::Open { head }),
      Just(PullRequest::NotOpen),
    ]),
    option::of(commit_id()),
    option::of(check_state().prop_map(|ci_gate| RequiredChecks { ci_gate })),
    option::of(bot_reviews()),
    option::of((small_count(), small_count()).prop_map(|(total, unresolved)| ReviewThreads { total, unresolved })),
    option::of(skip_comment()),
    (option::of(merge_queue()), option::of(enqueue()), option::of(auto_merge()), option::of(plain_merge())),
  )
    .prop_map(
      |(
        pull_request,
        local_head,
        required_checks,
        bot_reviews,
        review_threads,
        skip_comment,
        (merge_queue, enqueue, auto_merge, plain_merge),
      )| {
        Observations {
          pull_request,
          local_head,
          required_checks,
          bot_reviews,
          review_threads,
          skip_comment,
          merge_queue,
          enqueue,
          auto_merge,
          plain_merge,
        }
      },
    )
}

/// Observations in which every check before the merge passes, with one field replaced at random, so that the later
/// checks and the merge are reached often.
fn passing_observations() -> impl Strategy<Value = Observations> {
  (observations(), prop_oneof![Just(REVIEWED), skipped_reviews()], 0..10_usize).prop_map(|(random, reviews, keep)| {
    let mut passing = Observations {
      bot_reviews: Some(reviews),
      skip_comment: random.skip_comment,
      merge_queue: random.merge_queue,
      enqueue: random.enqueue,
      auto_merge: random.auto_merge,
      plain_merge: random.plain_merge,
      ..passing()
    };
    match keep {
      | 0 => passing.pull_request = random.pull_request,
      | 1 => passing.local_head = random.local_head,
      | 2 => passing.required_checks = random.required_checks,
      | 3 => passing.review_threads = random.review_threads,
      | 4 => passing.bot_reviews = random.bot_reviews,
      | _ => {},
    }
    passing
  })
}

fn any_observations() -> BoxedStrategy<Observations> {
  prop_oneof![observations().boxed(), passing_observations().boxed()].boxed()
}

/// Codex reviewed the head, and so did `CodeRabbit`, right after the pull request became ready.
const REVIEWED: BotReviews = BotReviews {
  codex: CodexReview::Completed { commit: HEAD },
  code_rabbit: Some(CodeRabbitCheck {
    status: CheckRunStatus::Completed,
    conclusion: CheckRunConclusion::Success,
    elapsed_secs: 0,
  }),
  ready_elapsed_secs: Some(0),
  first_ci_elapsed_secs: Some(0),
};

/// Codex reviewed the head, and the pull request waited exactly long enough for a rate limited `CodeRabbit`.
const RATE_LIMITED: BotReviews = BotReviews {
  code_rabbit: Some(CodeRabbitCheck {
    status: CheckRunStatus::Completed,
    conclusion: CheckRunConclusion::Neutral,
    elapsed_secs: MAX_CODERABBIT_WAIT_SECS,
  }),
  ready_elapsed_secs: Some(MAX_CODERABBIT_WAIT_SECS),
  first_ci_elapsed_secs: Some(MAX_CODERABBIT_WAIT_SECS),
  ..REVIEWED
};

/// Every check before the merge passes; the merge itself is not observed yet.
const fn passing() -> Observations {
  Observations {
    pull_request: Some(PullRequest::Open { head: HEAD }),
    local_head: Some(HEAD),
    required_checks: Some(RequiredChecks { ci_gate: CheckState::Passed }),
    bot_reviews: Some(REVIEWED),
    review_threads: Some(ReviewThreads { total: 3, unresolved: 0 }),
    skip_comment: None,
    merge_queue: None,
    enqueue: None,
    auto_merge: None,
    plain_merge: None,
  }
}

/// Every check before the merge passes on a base without a merge queue.
const fn passing_without_queue() -> Observations {
  Observations { merge_queue: Some(MergeQueue::NotRequired), ..passing() }
}

fn codex_reviewed(head: CommitId, o: &Observations) -> bool {
  o.bot_reviews.is_some_and(|reviews| reviews.codex == CodexReview::Completed { commit: head })
}

fn code_rabbit_reviewed(o: &Observations) -> bool {
  let run = o.bot_reviews.and_then(|reviews| reviews.code_rabbit);
  run.is_some_and(|run| run.status == CheckRunStatus::Completed && run.conclusion == CheckRunConclusion::Success)
}

/// Every wait that there is took 15 minutes, and the waits since the pull request became ready and since CI first ran
/// are known.
fn waited_for_code_rabbit(o: &Observations) -> bool {
  let waited = |secs: u64| secs >= 900;
  o.bot_reviews.is_some_and(|reviews| {
    reviews.ready_elapsed_secs.is_some_and(waited)
      && reviews.first_ci_elapsed_secs.is_some_and(waited)
      && reviews.code_rabbit.is_none_or(|run| waited(run.elapsed_secs))
  })
}

/// The checks before the merge, as the Lean proofs state them.
fn passes_before_merge(request: Request, o: &Observations) -> bool {
  let Some(PullRequest::Open { head }) = o.pull_request else {
    return false;
  };
  (request.number_given || o.local_head == Some(head))
    && o.required_checks == Some(RequiredChecks { ci_gate: CheckState::Passed })
    && codex_reviewed(head, o)
    && (code_rabbit_reviewed(o) || waited_for_code_rabbit(o))
    && matches!(o.review_threads, Some(ReviewThreads { total, unresolved: 0 }) if total <= MAX_REVIEW_THREADS)
}

/// `CodeRabbit` finished its review, or the pull request says that it was skipped.
fn skip_is_recorded(o: &Observations) -> bool {
  code_rabbit_reviewed(o) || o.skip_comment == Some(SkipComment::Recorded)
}

/// The merge was confirmed: `--auto` merged it, or the plain merge after a refused `--auto` merged it.
fn merge_confirmed(o: &Observations) -> bool {
  matches!(o.auto_merge, Some(AutoMerge::Accepted { merged: true, .. }))
    || (o.auto_merge == Some(AutoMerge::Rejected) && o.plain_merge == Some(PlainMerge::Merged))
}

fn outcome_of(step: Step) -> Option<Outcome> {
  match step {
    | Step::Finish(reason) => Some(reason.outcome()),
    | Step::Observe(_) => None,
  }
}

/// The commit a merge or the merge queue is pinned to, when the step asks for one.
const fn merge_head(step: Step) -> Option<CommitId> {
  match step {
    | Step::Observe(Need::Enqueue { head } | Need::AutoMerge { head } | Need::PlainMerge { head }) => Some(head),
    | _ => None,
  }
}

/// The step runs `gh pr merge`, which asks for auto-merge on a base with a merge queue.
const fn is_gh_pr_merge(step: Step) -> bool {
  matches!(step, Step::Observe(Need::AutoMerge { .. } | Need::PlainMerge { .. }))
}

/// Every check before the merge passes, it is not `--dry-run`, a skipped `CodeRabbit` is recorded, and the last observation of the merge says that the
/// pull request is in the merge queue: it already was, the request to enter it was confirmed, `--auto` put it there
/// without merging it, or the plain merge after a refused `--auto` put it there.
fn queued_after_every_check(request: Request, o: &Observations) -> bool {
  if request.dry_run || !passes_before_merge(request, o) || !skip_is_recorded(o) {
    return false;
  }
  match o.merge_queue {
    | Some(MergeQueue::Queued) => true,
    | Some(MergeQueue::Required) => o.enqueue == Some(Enqueue::Queued),
    | Some(MergeQueue::NotRequired) => match o.auto_merge {
      | Some(AutoMerge::Accepted { merged, in_queue, .. }) => !merged && in_queue,
      | Some(AutoMerge::Rejected) => o.plain_merge == Some(PlainMerge::Queued),
      | None => false,
    },
    | Some(MergeQueue::Unreadable) | None => false,
  }
}

fn is_merge(step: Step) -> bool {
  merge_head(step).is_some()
}

fn not_yet_observed(need: Need, o: &Observations) -> bool {
  match need {
    | Need::PullRequest => o.pull_request.is_none(),
    | Need::LocalHead => o.local_head.is_none(),
    | Need::RequiredChecks => o.required_checks.is_none(),
    | Need::BotReviews => o.bot_reviews.is_none(),
    | Need::ReviewThreads => o.review_threads.is_none(),
    | Need::CommentCodeRabbitSkipped { .. } => o.skip_comment.is_none(),
    | Need::MergeQueue => o.merge_queue.is_none(),
    | Need::Enqueue { .. } => o.enqueue.is_none(),
    | Need::AutoMerge { .. } => o.auto_merge.is_none(),
    | Need::PlainMerge { .. } => o.plain_merge.is_none(),
  }
}

/// Fills the needed field from `answers`, as the caller does.
fn record(need: Need, o: &mut Observations, answers: &Observations) {
  match need {
    | Need::PullRequest => o.pull_request = answers.pull_request,
    | Need::LocalHead => o.local_head = answers.local_head,
    | Need::RequiredChecks => o.required_checks = answers.required_checks,
    | Need::BotReviews => o.bot_reviews = answers.bot_reviews,
    | Need::ReviewThreads => o.review_threads = answers.review_threads,
    | Need::CommentCodeRabbitSkipped { .. } => o.skip_comment = answers.skip_comment,
    | Need::MergeQueue => o.merge_queue = answers.merge_queue,
    | Need::Enqueue { .. } => o.enqueue = answers.enqueue,
    | Need::AutoMerge { .. } => o.auto_merge = answers.auto_merge,
    | Need::PlainMerge { .. } => o.plain_merge = answers.plain_merge,
  }
}

const NUMBER: Request = Request { dry_run: false, number_given: true };
const BRANCH: Request = Request { dry_run: false, number_given: false };

#[test]
fn reads_in_the_order_of_the_shell_script() {
  let answers = Observations {
    bot_reviews: Some(RATE_LIMITED),
    skip_comment: Some(SkipComment::Recorded),
    auto_merge: Some(AutoMerge::Rejected),
    plain_merge: Some(PlainMerge::Merged),
    ..passing_without_queue()
  };
  let mut o = Observations::NONE;
  let mut needs = Vec::new();
  let reason = loop {
    match decide(BRANCH, &o) {
      | Step::Finish(reason) => break reason,
      | Step::Observe(need) => {
        needs.push(need);
        record(need, &mut o, &answers);
      },
    }
  };
  assert_eq!(
    needs,
    [
      Need::PullRequest,
      Need::LocalHead,
      Need::RequiredChecks,
      Need::BotReviews,
      Need::ReviewThreads,
      Need::CommentCodeRabbitSkipped { head: HEAD },
      Need::MergeQueue,
      Need::AutoMerge { head: HEAD },
      Need::PlainMerge { head: HEAD },
    ]
  );
  assert_eq!(reason, Reason::Merged);
}

#[test]
fn a_base_with_a_merge_queue_enqueues_without_gh_pr_merge() {
  let queue = Observations { merge_queue: Some(MergeQueue::Required), ..passing() };
  assert_eq!(decide(NUMBER, &queue), Step::Observe(Need::Enqueue { head: HEAD }));
  let enqueued = |enqueue| decide(NUMBER, &Observations { enqueue: Some(enqueue), ..queue });
  assert_eq!(enqueued(Enqueue::Queued), Step::Finish(Reason::AddedToMergeQueue));
  assert_eq!(enqueued(Enqueue::Rejected), Step::Finish(Reason::EnqueueRejected));
  assert_eq!(enqueued(Enqueue::Unconfirmed), Step::Finish(Reason::EnqueueUnconfirmed));
  let already = Observations { merge_queue: Some(MergeQueue::Queued), ..passing() };
  assert_eq!(decide(NUMBER, &already), Step::Finish(Reason::AlreadyInMergeQueue));
  let unreadable = Observations { merge_queue: Some(MergeQueue::Unreadable), ..passing() };
  assert_eq!(decide(NUMBER, &unreadable), Step::Finish(Reason::MergeQueueUnreadable));
  assert_eq!(Reason::AlreadyInMergeQueue.outcome(), Outcome::PartialSuccess);
  assert_eq!(Reason::EnqueueRejected.outcome(), Outcome::Fail);
  assert_eq!(Reason::EnqueueUnconfirmed.outcome(), Outcome::Fail);
  assert_eq!(Reason::MergeQueueUnreadable.outcome(), Outcome::Fail);
}

#[test]
fn a_plain_merge_that_enters_the_queue_partially_succeeds() {
  let o = Observations {
    auto_merge: Some(AutoMerge::Rejected),
    plain_merge: Some(PlainMerge::Queued),
    ..passing_without_queue()
  };
  assert_eq!(decide(NUMBER, &o), Step::Finish(Reason::AddedToMergeQueue));
}

#[test]
fn a_given_number_skips_the_local_head() {
  let o = Observations { local_head: None, ..passing_without_queue() };
  assert_eq!(decide(NUMBER, &o), Step::Observe(Need::AutoMerge { head: HEAD }));
  assert_eq!(decide(BRANCH, &o), Step::Observe(Need::LocalHead));
}

#[test]
fn a_local_head_that_differs_in_one_byte_is_a_mismatch() {
  let mut local_head = HEAD;
  local_head.0[19] = 0;
  let o = Observations { local_head: Some(local_head), ..passing() };
  assert_eq!(decide(BRANCH, &o), Step::Finish(Reason::HeadMismatch));
  assert!(HEAD.same(HEAD));
  assert!(!HEAD.same(local_head));
}

#[test]
fn dry_run_stops_before_the_merge() {
  let request = Request { dry_run: true, number_given: true };
  assert_eq!(decide(request, &passing()), Step::Finish(Reason::DryRunPassed));
  assert_eq!(Reason::DryRunPassed.outcome(), Outcome::Success);
}

#[test]
fn threads_over_one_page_fail_before_unresolved_threads() {
  let threads =
    |total, unresolved| Observations { review_threads: Some(ReviewThreads { total, unresolved }), ..passing() };
  assert_eq!(decide(NUMBER, &threads(101, 0)), Step::Finish(Reason::TooManyReviewThreads));
  assert_eq!(decide(NUMBER, &threads(101, 2)), Step::Finish(Reason::TooManyReviewThreads));
  assert_eq!(decide(NUMBER, &threads(100, 0)), Step::Observe(Need::MergeQueue));
  assert_eq!(decide(NUMBER, &threads(100, 1)), Step::Finish(Reason::UnresolvedReviewThreads));
}

#[test]
fn codex_must_review_the_head_however_long_it_takes() {
  let mut old = HEAD;
  old.0[19] = 0;
  for (codex, reason) in [
    (CodexReview::Absent, Reason::CodexReviewAbsent),
    (CodexReview::Unreadable, Reason::CodexReviewUnreadable),
    (CodexReview::NotFinished, Reason::CodexReviewNotFinished),
    (CodexReview::Completed { commit: old }, Reason::CodexReviewOutdated),
  ] {
    for reviews in [REVIEWED, RATE_LIMITED] {
      let o = Observations { bot_reviews: Some(BotReviews { codex, ..reviews }), ..passing() };
      assert_eq!(decide(NUMBER, &o), Step::Finish(reason));
      assert_eq!(reason.outcome(), Outcome::Retry);
    }
  }
}

#[test]
fn only_a_successful_check_run_is_a_finished_code_rabbit_review() {
  let completed = |status, conclusion| CodeRabbitCheck { status, conclusion, elapsed_secs: 0 }.review_completed();
  assert!(completed(CheckRunStatus::Completed, CheckRunConclusion::Success));
  for conclusion in [CheckRunConclusion::Neutral, CheckRunConclusion::Skipped, CheckRunConclusion::Other] {
    assert!(!completed(CheckRunStatus::Completed, conclusion));
  }
  assert!(!completed(CheckRunStatus::Other, CheckRunConclusion::Success));
}

#[test]
fn each_wait_for_code_rabbit_holds_the_merge_back() {
  let check = RATE_LIMITED.code_rabbit.unwrap();
  let short = MAX_CODERABBIT_WAIT_SECS - 1;
  for reviews in [
    BotReviews { ready_elapsed_secs: Some(short), ..RATE_LIMITED },
    BotReviews { ready_elapsed_secs: None, ..RATE_LIMITED },
    BotReviews { first_ci_elapsed_secs: Some(short), ..RATE_LIMITED },
    BotReviews { first_ci_elapsed_secs: None, ..RATE_LIMITED },
    BotReviews { code_rabbit: Some(CodeRabbitCheck { elapsed_secs: short, ..check }), ..RATE_LIMITED },
  ] {
    let o = Observations { bot_reviews: Some(reviews), ..passing() };
    assert_eq!(decide(NUMBER, &o), Step::Finish(Reason::CodeRabbitReviewNotFinished), "{reviews:?}");
  }
  assert_eq!(Reason::CodeRabbitReviewNotFinished.outcome(), Outcome::Retry);
}

#[test]
fn a_skipped_code_rabbit_is_recorded_right_before_the_merge() {
  let skipped = Observations { bot_reviews: Some(RATE_LIMITED), ..passing() };
  let comment = Step::Observe(Need::CommentCodeRabbitSkipped { head: HEAD });
  assert_eq!(decide(NUMBER, &skipped), comment);
  let without_check = BotReviews { code_rabbit: None, ..RATE_LIMITED };
  assert_eq!(decide(NUMBER, &Observations { bot_reviews: Some(without_check), ..skipped }), comment);
  let commented = |skip_comment| decide(NUMBER, &Observations { skip_comment: Some(skip_comment), ..skipped });
  assert_eq!(commented(SkipComment::Recorded), Step::Observe(Need::MergeQueue));
  assert_eq!(commented(SkipComment::Failed), Step::Finish(Reason::SkipCommentFailed));
  assert_eq!(Reason::SkipCommentFailed.outcome(), Outcome::Fail);

  let unresolved = Observations { review_threads: Some(ReviewThreads { total: 3, unresolved: 1 }), ..skipped };
  assert_eq!(decide(NUMBER, &unresolved), Step::Finish(Reason::UnresolvedReviewThreads));
  let dry_run = Request { dry_run: true, number_given: true };
  assert_eq!(decide(dry_run, &skipped), Step::Finish(Reason::DryRunPassed));
}

#[test]
fn auto_merge_results() {
  let accepted = |merged, in_queue, auto_merge_enabled| Observations {
    auto_merge: Some(AutoMerge::Accepted { merged, in_queue, auto_merge_enabled }),
    ..passing_without_queue()
  };
  assert_eq!(decide(NUMBER, &accepted(true, true, true)), Step::Finish(Reason::MergedByAutoMerge));
  assert_eq!(decide(NUMBER, &accepted(false, true, true)), Step::Finish(Reason::AddedToMergeQueue));
  assert_eq!(decide(NUMBER, &accepted(false, false, true)), Step::Finish(Reason::AutoMergeEnabled));
  assert_eq!(decide(NUMBER, &accepted(false, false, false)), Step::Finish(Reason::AutoMergeUnconfirmed));
  assert_eq!(Reason::AddedToMergeQueue.outcome(), Outcome::PartialSuccess);
  assert_eq!(Reason::AutoMergeUnconfirmed.outcome(), Outcome::Fail);
}

#[test]
fn check_state_examples() {
  assert_eq!(CheckState::of(&[]), CheckState::NotFinished);
  assert_eq!(CheckState::of(&[Bucket::Pass]), CheckState::Passed);
  assert_eq!(CheckState::of(&[Bucket::Pass, Bucket::Other]), CheckState::Failed);
  assert_eq!(CheckState::of(&[Bucket::Other, Bucket::Pending]), CheckState::NotFinished);
}

proptest! {
  #![proptest_config(ProptestConfig::with_cases(4096))]

  // MergePr.lean の decide_success_spec。
  #[test]
  fn success_needs_every_check_and_a_confirmed_merge(request in request(), o in any_observations()) {
    if outcome_of(decide(request, &o)) == Some(Outcome::Success) {
      prop_assert!(passes_before_merge(request, &o));
      prop_assert!(request.dry_run || merge_confirmed(&o));
    }
  }

  // MergePr.lean の decide_merge_spec。
  #[test]
  fn merges_only_after_every_check(request in request(), o in any_observations()) {
    if is_merge(decide(request, &o)) {
      prop_assert!(passes_before_merge(request, &o));
      prop_assert!(!request.dry_run);
    }
  }

  // MergePr.lean の decide_skip_recorded_spec。CodeRabbit を飛ばすマージは、それをコメントに残した後だけ。
  #[test]
  fn a_merge_without_code_rabbit_is_recorded(request in request(), o in any_observations()) {
    let step = decide(request, &o);
    let success = matches!(outcome_of(step), Some(Outcome::Success | Outcome::PartialSuccess));
    if is_merge(step) || (success && !request.dry_run) {
      prop_assert!(skip_is_recorded(&o));
    }
  }

  // MergePr.lean の decide_skip_comment_spec。
  #[test]
  fn a_skip_comment_needs_every_check(request in request(), o in any_observations()) {
    if let Step::Observe(Need::CommentCodeRabbitSkipped { head }) = decide(request, &o) {
      prop_assert!(passes_before_merge(request, &o));
      prop_assert!(!request.dry_run);
      prop_assert!(!code_rabbit_reviewed(&o));
      prop_assert_eq!(o.pull_request, Some(PullRequest::Open { head }));
    }
  }

  // MergePr.lean の decide_unfinished_review_spec。
  #[test]
  fn an_unfinished_review_retries(request in request(), o in any_observations(), reviews in bot_reviews()) {
    let o = Observations {
      pull_request: Some(PullRequest::Open { head: HEAD }),
      local_head: Some(HEAD),
      required_checks: Some(RequiredChecks { ci_gate: CheckState::Passed }),
      bot_reviews: Some(reviews),
      ..o
    };
    if !codex_reviewed(HEAD, &o) || !(code_rabbit_reviewed(&o) || waited_for_code_rabbit(&o)) {
      prop_assert_eq!(outcome_of(decide(request, &o)), Some(Outcome::Retry));
    }
  }

  // MergePr.lean の decide_merge_head_spec。マージは、読んだ PR の HEAD に固定する。
  #[test]
  fn a_merge_is_pinned_to_the_head_that_was_read(request in request(), o in any_observations()) {
    if let Some(head) = merge_head(decide(request, &o)) {
      prop_assert_eq!(o.pull_request, Some(PullRequest::Open { head }));
    }
  }

  // MergePr.lean の decide_queued_is_partial_success。マージの前の検査を通り、マージの最後の観測が PR はキューに
  // あると言うなら PARTIAL_SUCCESS。
  #[test]
  fn queued_is_partial_success(request in request(), o in any_observations()) {
    if queued_after_every_check(request, &o) {
      prop_assert_eq!(outcome_of(decide(request, &o)), Some(Outcome::PartialSuccess));
    }
  }

  // MergePr.lean の decide_merge_queue_never_auto_merges。キューのある base では gh pr merge を使わない。
  #[test]
  fn a_merge_queue_never_runs_gh_pr_merge(
    request in request(),
    o in any_observations(),
    merge_queue in prop_oneof![Just(MergeQueue::Required), Just(MergeQueue::Queued)],
  ) {
    let o = Observations { merge_queue: Some(merge_queue), ..o };
    prop_assert!(!is_gh_pr_merge(decide(request, &o)));
  }

  #[test]
  fn same_compares_every_byte(a in commit_id(), b in commit_id()) {
    prop_assert_eq!(a.same(b), a == b);
  }

  // MergePr.lean の decide_unresolved_spec。
  #[test]
  fn an_unresolved_thread_never_merges(request in request(), o in any_observations(), unresolved in 1..=u64::MAX) {
    let total = o.review_threads.map_or(0, |threads| threads.total);
    let o = Observations { review_threads: Some(ReviewThreads { total, unresolved }), ..o };
    let step = decide(request, &o);
    prop_assert!(!is_merge(step));
    prop_assert!(!matches!(outcome_of(step), Some(Outcome::Success | Outcome::PartialSuccess)));
  }

  // MergePr.lean の decide_not_finished_spec。
  #[test]
  fn an_unfinished_check_without_a_failed_one_retries(
    request in request(),
    o in any_observations(),
  ) {
    let o = Observations {
      pull_request: Some(PullRequest::Open { head: HEAD }),
      local_head: Some(HEAD),
      required_checks: Some(RequiredChecks { ci_gate: CheckState::NotFinished }),
      ..o
    };
    prop_assert_eq!(outcome_of(decide(request, &o)), Some(Outcome::Retry));
  }

  // MergePr.lean の decide_ci_gate_not_finished_spec。
  #[test]
  fn an_unfinished_ci_gate_retries(request in request(), o in any_observations()) {
    let o = Observations {
      pull_request: Some(PullRequest::Open { head: HEAD }),
      local_head: Some(HEAD),
      required_checks: Some(RequiredChecks { ci_gate: CheckState::NotFinished }),
      ..o
    };
    prop_assert_eq!(decide(request, &o), Step::Finish(Reason::CheckNotFinished(RequiredCheck::CiGate)));
  }

  // MergePr.lean の decide_observe_spec。
  #[test]
  fn asks_only_for_what_is_not_observed(request in request(), o in any_observations()) {
    if let Step::Observe(need) = decide(request, &o) {
      prop_assert!(not_yet_observed(need, &o));
    }
  }

  // 呼び出しのループは、観測を1つずつ埋めれば、どの答えでも10回以内に終わる。
  #[test]
  fn the_caller_loop_finishes(request in request(), answers in any_observations()) {
    let answers = Observations {
      pull_request: answers.pull_request.or(Some(PullRequest::Open { head: HEAD })),
      local_head: answers.local_head.or(Some(HEAD)),
      required_checks: answers.required_checks.or(passing().required_checks),
      bot_reviews: answers.bot_reviews.or(Some(RATE_LIMITED)),
      review_threads: answers.review_threads.or(passing().review_threads),
      skip_comment: answers.skip_comment.or(Some(SkipComment::Recorded)),
      merge_queue: answers.merge_queue.or(Some(MergeQueue::NotRequired)),
      enqueue: answers.enqueue.or(Some(Enqueue::Queued)),
      auto_merge: answers.auto_merge.or(Some(AutoMerge::Rejected)),
      plain_merge: answers.plain_merge.or(Some(PlainMerge::Merged)),
    };
    let mut o = Observations::NONE;
    let mut finished = false;
    for _ in 0..=10 {
      match decide(request, &o) {
        | Step::Finish(_) => {
          finished = true;
          break;
        },
        | Step::Observe(need) => record(need, &mut o, &answers),
      }
    }
    prop_assert!(finished);
  }

  // MergePr.lean の CheckState.of_spec。
  #[test]
  fn check_state_summarises_the_buckets(
    buckets in proptest::collection::vec(prop_oneof![Just(Bucket::Pass), Just(Bucket::Pending), Just(Bucket::Other)], 0..6),
  ) {
    let expected = if buckets.is_empty() || buckets.contains(&Bucket::Pending) {
      CheckState::NotFinished
    } else if buckets.iter().all(|bucket| *bucket == Bucket::Pass) {
      CheckState::Passed
    } else {
      CheckState::Failed
    };
    prop_assert_eq!(CheckState::of(&buckets), expected);
  }
}
