// TAKT のマージ工程（scripts/takt/merge-pr.sh）の判断の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/merge_pr、MBT の driver は
// crates/fraktory-tool-decision/tests/merge_pr_mbt.rs、Lean の証明は verification/lean/FraktoryVerification/Tooling/MergePr.lean
// にある。
//
// - 観測したものから、次に観測するものか、終わる理由を決める処理（merge_pr::decide）
//
// runMerge は、観測の答えを最初にまとめて選び、decide を呼び出し側のループのように最後まで進めた道筋（求めた観測の
// 列、固定した HEAD、理由、結果の語）を状態に置く。答えの種類の名前は Rust の列挙型の名前と同じ綴りにし、driver は
// 綴りを Rust の値に変えて decide に渡す。
module merge_pr {
  // 観測の答え。綴りは Rust の merge_pr の型の構成子の名前。
  type Answers = {
    dry_run: bool,
    number_given: bool,
    // PullRequest: "Unreadable" | "NotOpen" | "Open"
    pull_request: str,
    // コミットは "a" か "b" で、driver は最後のバイトだけが違う2つの CommitId に変える。
    pr_head: str,
    local_head: str,
    // CheckState: "NotFinished" | "Failed" | "Passed"
    ci_gate: str,
    // CodexReview: "Absent" | "Unreadable" | "NotFinished" | "Completed"。codex_commit は "Completed" のときだけ使う。
    codex: str,
    codex_commit: str,
    // CodeRabbit のチェック。"Absent" は、HEAD にチェックが無いこと。
    // CheckRunStatus: "Completed" | "Other"、CheckRunConclusion: "Success" | "Neutral" | "Skipped" | "Other"
    cr_status: str,
    cr_conclusion: str,
    // 待ち始めからの経過秒。PR が Ready になってから、HEAD で最初に CI が動いてから、CodeRabbit のチェックが
    // 始まってから。負の値は読めないこと（None）。cr_secs はチェックが無ければ使わない。
    ready_secs: int,
    first_ci_secs: int,
    cr_secs: int,
    threads_total: int,
    threads_unresolved: int,
    // SkipComment: "Recorded" | "Failed"
    skip_comment: str,
    // MergeQueue: "Unreadable" | "NotRequired" | "Required" | "Queued"
    merge_queue: str,
    // Enqueue: "Queued" | "Rejected" | "Unconfirmed"
    enqueue: str,
    // AutoMerge: "Rejected" | "Accepted"。auto_* は "Accepted" のときだけ使う。
    auto_merge: str,
    auto_merged: bool,
    auto_in_queue: bool,
    auto_enabled: bool,
    // PlainMerge: "Rejected" | "Unconfirmed" | "Merged" | "Queued"
    plain_merge: str,
  }

  // decide を最後まで進めた道筋。head は、マージかキューへの投入を求めたときに固定した HEAD で、求めなければ ""。
  type Path = { needs: List[str], head: str, reason: str }

  pure val MAX_REVIEW_THREADS = 100
  pure val MAX_CODERABBIT_WAIT_SECS = 900

  pure def finish(needs: List[str], reason: str): Path = { needs: needs, head: "", reason: reason }

  pure def checkReason(state: str): str =
    if (state == "NotFinished") "CheckNotFinished(CiGate)" else "CheckFailed(CiGate)"

  pure def codexReason(codex: str): str =
    if (codex == "Absent") "CodexReviewAbsent"
    else if (codex == "Unreadable") "CodexReviewUnreadable"
    else "CodexReviewNotFinished"

  // CodeRabbit のレビューが終わったと数えるのは、チェックが成功で終わったときだけ。
  pure def codeRabbitCompleted(a: Answers): bool =
    a.cr_status == "Completed" and a.cr_conclusion == "Success"

  pure def shorter(x: int, y: int): int = if (x < y) x else y

  // CodeRabbit を待った秒数。3つの経過秒のうち、いちばん短いもの。Ready か最初の CI の時刻が読めなければ、待ち始めて
  // いないと数える。
  pure def waitSecs(a: Answers): int =
    if (a.ready_secs < 0 or a.first_ci_secs < 0) 0
    else {
      val secs = shorter(a.ready_secs, a.first_ci_secs)
      if (a.cr_status == "Absent") secs else shorter(secs, a.cr_secs)
    }

  // マージの前の検査をすべて通った後の道筋。
  pure def merging(a: Answers, before: List[str]): Path = {
    val n1 = before.append("MergeQueue")
    if (a.merge_queue == "Unreadable") finish(n1, "MergeQueueUnreadable")
    else if (a.merge_queue == "Queued") finish(n1, "AlreadyInMergeQueue")
    else if (a.merge_queue == "Required") {
      val reason =
        if (a.enqueue == "Queued") "AddedToMergeQueue"
        else if (a.enqueue == "Rejected") "EnqueueRejected"
        else "EnqueueUnconfirmed"
      { needs: n1.append("Enqueue"), head: a.pr_head, reason: reason }
    } else {
      val n2 = n1.append("AutoMerge")
      if (a.auto_merge == "Accepted") {
        val reason =
          if (a.auto_merged) "MergedByAutoMerge"
          else if (a.auto_in_queue) "AddedToMergeQueue"
          else if (a.auto_enabled) "AutoMergeEnabled"
          else "AutoMergeUnconfirmed"
        { needs: n2, head: a.pr_head, reason: reason }
      } else {
        val reason =
          if (a.plain_merge == "Rejected") "MergeRejected"
          else if (a.plain_merge == "Unconfirmed") "MergeUnconfirmed"
          else if (a.plain_merge == "Queued") "AddedToMergeQueue"
          else "Merged"
        { needs: n2.append("PlainMerge"), head: a.pr_head, reason: reason }
      }
    }
  }

  // decide の判断の順番。最初に通らなかったところで終わる。
  pure def decision(a: Answers): Path = {
    val n1 = ["PullRequest"]
    val n2 = if (a.number_given) n1 else n1.append("LocalHead")
    val n3 = n2.append("RequiredChecks")
    val n4 = n3.append("BotReviews")
    val n5 = n4.append("ReviewThreads")
    val skipped = not(codeRabbitCompleted(a))
    val n6 = if (skipped) n5.append("CommentCodeRabbitSkipped") else n5
    if (a.pull_request == "Unreadable") finish(n1, "PullRequestUnreadable")
    else if (a.pull_request == "NotOpen") finish(n1, "PullRequestNotOpen")
    else if (not(a.number_given) and a.local_head != a.pr_head) finish(n2, "HeadMismatch")
    else if (a.ci_gate != "Passed") finish(n3, checkReason(a.ci_gate))
    else if (a.codex != "Completed") finish(n4, codexReason(a.codex))
    else if (a.codex_commit != a.pr_head) finish(n4, "CodexReviewOutdated")
    else if (skipped and waitSecs(a) < MAX_CODERABBIT_WAIT_SECS) finish(n4, "CodeRabbitReviewNotFinished")
    else if (a.threads_total > MAX_REVIEW_THREADS) finish(n5, "TooManyReviewThreads")
    else if (a.threads_unresolved > 0) finish(n5, "UnresolvedReviewThreads")
    else if (a.dry_run) finish(n5, "DryRunPassed")
    else if (skipped and a.skip_comment != "Recorded") finish(n6, "SkipCommentFailed")
    else merging(a, n6)
  }

  pure val RETRY_REASONS = Set(
    "CheckNotFinished(CiGate)", "CodexReviewAbsent", "CodexReviewUnreadable", "CodexReviewNotFinished",
    "CodexReviewOutdated", "CodeRabbitReviewNotFinished",
  )

  // 理由ごとの結果の語。merge-pr.sh の冒頭の約束の表。
  pure def outcomeOf(reason: str): str =
    if (Set("DryRunPassed", "MergedByAutoMerge", "Merged").contains(reason)) "SUCCESS"
    else if (Set("AddedToMergeQueue", "AlreadyInMergeQueue", "AutoMergeEnabled").contains(reason)) "PARTIAL_SUCCESS"
    else if (RETRY_REASONS.contains(reason)) "RETRY"
    else "FAIL"

  // Codex が、読んだ PR の HEAD のレビューを終えた。
  pure def codexReviewedHead(a: Answers): bool = a.codex == "Completed" and a.codex_commit == a.pr_head

  // CodeRabbit のチェックが成功で終わった。codeRabbitCompleted と同じ式で書かないのは、passesBeforeMerge と同じ理由。
  pure def codeRabbitReviewed(a: Answers): bool =
    not(a.cr_status != "Completed" or Set("Neutral", "Skipped", "Other").contains(a.cr_conclusion))

  // 3つの経過秒のうちあるものが、どれも 15 分以上である。Ready か最初の CI の時刻が読めなければ、待ち終わっていない。
  pure def waitedForCodeRabbit(a: Answers): bool = and {
    a.ready_secs >= 900,
    a.first_ci_secs >= 900,
    a.cr_status == "Absent" or a.cr_secs >= 900,
  }

  // マージの前に通るべき条件。decision と同じ式で書かない。変異が decision に当たったときに、ここが巻き込まれない
  // ようにするため。
  pure def passesBeforeMerge(a: Answers): bool = and {
    a.pull_request == "Open",
    a.number_given or a.local_head == a.pr_head,
    a.ci_gate == "Passed",
    codexReviewedHead(a),
    codeRabbitReviewed(a) or waitedForCodeRabbit(a),
    a.threads_total <= MAX_REVIEW_THREADS,
    a.threads_unresolved == 0,
  }

  // 求めた観測と、その答えから、マージを確かめたか。--auto でマージされたか、--auto を拒まれた後の通常のマージで
  // マージされた。
  pure def mergeConfirmed(a: Answers, needs: List[str]): bool = or {
    needs.indices().exists(i => needs[i] == "AutoMerge") and a.auto_merge == "Accepted" and a.auto_merged,
    needs.indices().exists(i => needs[i] == "PlainMerge") and a.plain_merge == "Merged",
  }

  // マージの前の条件を通り、--dry-run でなく、CodeRabbit を飛ばすならそれを残し、マージの最後の観測の答えが PR は
  // マージキューにあると言っている（マージはまだ終わっていない）。すでにキューにあったか、キューに入れたことを
  // 確かめたか、--auto がマージせずにキューに入れたか、--auto を拒まれた後の通常のマージがキューに入れた。decision の
  // 道筋を使わずに答えだけから決める。
  pure def queuedAfterEveryCheck(a: Answers): bool = and {
    passesBeforeMerge(a),
    not(a.dry_run),
    codeRabbitReviewed(a) or a.skip_comment == "Recorded",
    or {
      a.merge_queue == "Queued",
      a.merge_queue == "Required" and a.enqueue == "Queued",
      a.merge_queue == "NotRequired" and a.auto_merge == "Accepted" and not(a.auto_merged) and a.auto_in_queue,
      a.merge_queue == "NotRequired" and a.auto_merge == "Rejected" and a.plain_merge == "Queued",
    },
  }

  pure def asked(needs: List[str], need: str): bool = needs.indices().exists(i => needs[i] == need)

  // マージかキューへの投入を求めた。
  pure def mergeAsked(needs: List[str]): bool =
    asked(needs, "Enqueue") or asked(needs, "AutoMerge") or asked(needs, "PlainMerge")

  pure val PULL_REQUESTS = Set("Unreadable", "NotOpen", "Open")
  pure val HEADS = Set("a", "b")
  pure val CHECK_STATES = Set("NotFinished", "Failed", "Passed")
  pure val CODEX_REVIEWS = Set("Absent", "Unreadable", "NotFinished", "Completed")
  pure val CHECK_RUN_STATUSES = Set("Absent", "Completed", "Other")
  pure val CHECK_RUN_CONCLUSIONS = Set("Success", "Neutral", "Skipped", "Other")
  pure val WAITS = Set(-1, 899, 900)
  pure val THREAD_TOTALS = Set(0, 3, 100, 101)
  pure val THREAD_UNRESOLVED = Set(0, 1, 2)
  pure val SKIP_COMMENTS = Set("Recorded", "Failed")
  pure val MERGE_QUEUES = Set("Unreadable", "NotRequired", "Required", "Queued")
  pure val ENQUEUES = Set("Queued", "Rejected", "Unconfirmed")
  pure val AUTO_MERGES = Set("Rejected", "Accepted")
  pure val PLAIN_MERGES = Set("Rejected", "Unconfirmed", "Merged", "Queued")

  pure val NEEDS = Set(
    "PullRequest", "LocalHead", "RequiredChecks", "BotReviews", "ReviewThreads", "CommentCodeRabbitSkipped",
    "MergeQueue", "Enqueue", "AutoMerge", "PlainMerge",
  )

  // 直前に進めたマージの判断の答えと道筋。outcome は、まだ進めていなければ ""。
  var answers: Answers
  var needs: List[str]
  var pinned_head: str
  var reason: str
  var outcome: str

  pure val INITIAL_ANSWERS: Answers = {
    dry_run: false, number_given: true, pull_request: "Unreadable", pr_head: "a", local_head: "a",
    ci_gate: "NotFinished", codex: "Absent", codex_commit: "a", cr_status: "Absent", cr_conclusion: "Other",
    ready_secs: -1, first_ci_secs: -1, cr_secs: 900, threads_total: 0, threads_unresolved: 0, skip_comment: "Failed",
    merge_queue: "NotRequired", enqueue: "Queued", auto_merge: "Rejected", auto_merged: false,
    auto_in_queue: false, auto_enabled: false, plain_merge: "Merged",
  }

  action init = all {
    answers' = INITIAL_ANSWERS,
    needs' = [],
    pinned_head' = "",
    reason' = "",
    outcome' = "",
  }

  // focus は、答えをどこまで自由に選ぶかを決める。"any" はすべての答えを独立に選ぶ。"codex" は Codex のレビューを、
  // "code_rabbit" は CodeRabbit を待った時間とコメントを、"threads" はレビュースレッドを自由に選び、ほかのマージの前の
  // 答えは通るものから選ぶ。"merge" はマージの前の答えをすべて通るものから選ぶ。すべての答えを独立に選ぶと、マージの
  // 前の検査をすべて通る組はほとんど選ばれず、MBT がレビューの判断、キュー、マージの経路に届かないため。
  action runMerge = {
    nondet focus = Set("any", "codex", "code_rabbit", "threads", "merge").oneOf()
    val any_answer = focus == "any"
    val any_codex = any_answer or focus == "codex"
    val any_code_rabbit = any_answer or focus == "code_rabbit"
    val any_threads = any_answer or focus == "threads"
    nondet dry_run = Set(true, false).oneOf()
    nondet number_given = Set(true, false).oneOf()
    nondet pull_request = (if (any_answer) PULL_REQUESTS else Set("Open")).oneOf()
    nondet pr_head = HEADS.oneOf()
    nondet local_head = (if (any_answer) HEADS else Set(pr_head)).oneOf()
    nondet ci_gate = (if (any_answer) CHECK_STATES else Set("Passed")).oneOf()
    nondet codex = (if (any_codex) CODEX_REVIEWS else Set("Completed")).oneOf()
    nondet codex_commit = (if (any_codex) HEADS else Set(pr_head)).oneOf()
    nondet cr_status = CHECK_RUN_STATUSES.oneOf()
    nondet cr_conclusion = CHECK_RUN_CONCLUSIONS.oneOf()
    nondet ready_secs = (if (any_code_rabbit) WAITS else Set(900)).oneOf()
    nondet first_ci_secs = (if (any_code_rabbit) WAITS else Set(900)).oneOf()
    nondet cr_secs = (if (any_code_rabbit) Set(899, 900) else Set(900)).oneOf()
    nondet threads_total =
      (if (any_threads) THREAD_TOTALS else THREAD_TOTALS.filter(t => t <= MAX_REVIEW_THREADS)).oneOf()
    nondet threads_unresolved = (if (any_threads) THREAD_UNRESOLVED else Set(0)).oneOf()
    nondet skip_comment = (if (any_code_rabbit) SKIP_COMMENTS else Set("Recorded")).oneOf()
    nondet merge_queue = MERGE_QUEUES.oneOf()
    nondet enqueue = ENQUEUES.oneOf()
    nondet auto_merge = AUTO_MERGES.oneOf()
    nondet auto_merged = Set(true, false).oneOf()
    nondet auto_in_queue = Set(true, false).oneOf()
    nondet auto_enabled = Set(true, false).oneOf()
    nondet plain_merge = PLAIN_MERGES.oneOf()
    val a: Answers = {
      dry_run: dry_run, number_given: number_given, pull_request: pull_request, pr_head: pr_head,
      local_head: local_head, ci_gate: ci_gate, codex: codex, codex_commit: codex_commit,
      cr_status: cr_status, cr_conclusion: cr_conclusion,
      ready_secs: ready_secs, first_ci_secs: first_ci_secs, cr_secs: cr_secs,
      threads_total: threads_total, threads_unresolved: threads_unresolved, skip_comment: skip_comment,
      merge_queue: merge_queue, enqueue: enqueue, auto_merge: auto_merge,
      auto_merged: auto_merged, auto_in_queue: auto_in_queue, auto_enabled: auto_enabled, plain_merge: plain_merge,
    }
    val path = decision(a)
    all {
      answers' = a,
      needs' = path.needs,
      pinned_head' = path.head,
      reason' = path.reason,
      outcome' = outcomeOf(path.reason),
    }
  }

  action step = any { runMerge }

  // SUCCESS か PARTIAL_SUCCESS を返すのは、マージの前の条件がすべて通ったときだけ。
  val successNeedsEveryCheck =
    (outcome == "SUCCESS" or outcome == "PARTIAL_SUCCESS") implies passesBeforeMerge(answers)

  // SUCCESS は、--dry-run か、マージを確かめたときだけ。
  val successNeedsMergeOrDryRun =
    outcome == "SUCCESS" implies (answers.dry_run or mergeConfirmed(answers, needs))

  // 未解決のスレッドが1件でもあれば、マージもキューへの投入も求めず、SUCCESS も PARTIAL_SUCCESS も返さない。
  val unresolvedThreadNeverMerges =
    (outcome != "" and answers.threads_unresolved > 0) implies and {
      not(mergeAsked(needs)),
      not(outcome == "SUCCESS" or outcome == "PARTIAL_SUCCESS"),
    }

  // マージかキューへの投入を求めたなら、固定する HEAD は読んだ PR の HEAD と等しい。
  val pinnedHeadIsReadHead =
    mergeAsked(needs) implies
      (answers.pull_request == "Open" and pinned_head == answers.pr_head)

  // マージの前の条件を通り、マージの最後の観測が PR はマージキューにあると言うなら、PARTIAL_SUCCESS を返す（#65）。
  val queuedIsPartialSuccess =
    (outcome != "" and queuedAfterEveryCheck(answers)) implies outcome == "PARTIAL_SUCCESS"

  // base にマージキューが無いと読めたときだけ、gh pr merge を使う。キューのある base では gh pr merge は自動マージを
  // 頼み、GitHub が PR をマージできないと見ると、自動マージが付いたままキューに入らずに残るため（#65）。
  val mergeQueueNeverAutoMerges =
    (asked(needs, "AutoMerge") or asked(needs, "PlainMerge")) implies answers.merge_queue == "NotRequired"

  // 求めるのは、まだ観測していないものだけで、観測の種類の数（10）を超えない。呼び出し側のループは止まる。
  val observationLoopStops = and {
    needs.length() <= NEEDS.size(),
    needs.indices().forall(i => needs.indices().forall(j => i != j implies needs[i] != needs[j])),
  }

  val mergeNeedsCiGate =
    mergeAsked(needs) implies
      answers.ci_gate == "Passed"

  // マージ、キューへの投入、CodeRabbit を飛ばすコメントのどれかを求めたか、SUCCESS か PARTIAL_SUCCESS を返した。
  val proceeds = or {
    mergeAsked(needs),
    asked(needs, "CommentCodeRabbitSkipped"),
    outcome == "SUCCESS",
    outcome == "PARTIAL_SUCCESS",
  }

  // CodeRabbit を飛ばす経路も含めて、進むのは Fraktory CI Gate が成功し、Codex が HEAD のレビューを終え、未解決の
  // スレッドが無いときだけ。
  val mergeNeedsGateCodexAndThreads = proceeds implies and {
    answers.ci_gate == "Passed",
    codexReviewedHead(answers),
    answers.threads_unresolved == 0,
    answers.threads_total <= MAX_REVIEW_THREADS,
  }

  // Codex が HEAD のレビューを終えていなければ、どれだけ待っても進まない。
  val mergeNeedsCodexOnHead = proceeds implies codexReviewedHead(answers)

  // CodeRabbit のレビューが終わっていなければ、3つの経過秒のうちあるものがどれも 15 分以上のときだけ進む。
  val mergeNeedsCodeRabbitOrWait =
    proceeds implies (codeRabbitReviewed(answers) or waitedForCodeRabbit(answers))

  // CodeRabbit を飛ばしてマージに進むのは、それをコメントに残せたときだけ。
  val skippedCodeRabbitNeedsComment =
    (mergeAsked(needs) or (not(answers.dry_run) and (outcome == "SUCCESS" or outcome == "PARTIAL_SUCCESS"))) implies
      (codeRabbitReviewed(answers) or
        (asked(needs, "CommentCodeRabbitSkipped") and answers.skip_comment == "Recorded"))

  // CodeRabbit を飛ばすコメントを求めるのは、CodeRabbit のレビューが終わっておらず、ほかのマージの前の条件を通り、
  // --dry-run でないときだけ。
  val skipCommentNeedsEveryCheck =
    asked(needs, "CommentCodeRabbitSkipped") implies
      (passesBeforeMerge(answers) and not(answers.dry_run) and not(codeRabbitReviewed(answers)))

  // Fraktory CI Gate まで通り、Codex が HEAD のレビューを終えていないか、CodeRabbit を待ち終わっていなければ、RETRY。
  val unfinishedReviewRetries = and {
    outcome != "",
    answers.pull_request == "Open",
    answers.number_given or answers.local_head == answers.pr_head,
    answers.ci_gate == "Passed",
    not(codexReviewedHead(answers)) or not(codeRabbitReviewed(answers) or waitedForCodeRabbit(answers)),
  } implies outcome == "RETRY"

  val mergePrInvariant = and {
    mergeNeedsCiGate,
    mergeNeedsGateCodexAndThreads,
    mergeNeedsCodexOnHead,
    mergeNeedsCodeRabbitOrWait,
    skippedCodeRabbitNeedsComment,
    skipCommentNeedsEveryCheck,
    unfinishedReviewRetries,
    successNeedsEveryCheck,
    successNeedsMergeOrDryRun,
    unresolvedThreadNeverMerges,
    pinnedHeadIsReadHead,
    queuedIsPartialSuccess,
    mergeQueueNeverAutoMerges,
    observationLoopStops,
  }
}
