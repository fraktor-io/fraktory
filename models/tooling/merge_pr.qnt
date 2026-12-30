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
    threads_total: int,
    threads_unresolved: int,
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

  pure def finish(needs: List[str], reason: str): Path = { needs: needs, head: "", reason: reason }

  pure def checkReason(state: str): str =
    if (state == "NotFinished") "CheckNotFinished(CiGate)" else "CheckFailed(CiGate)"

  // decide の判断の順番。最初に通らなかったところで終わる。
  pure def decision(a: Answers): Path = {
    val n1 = ["PullRequest"]
    if (a.pull_request == "Unreadable") finish(n1, "PullRequestUnreadable")
    else if (a.pull_request == "NotOpen") finish(n1, "PullRequestNotOpen")
    else {
      val n2 = if (a.number_given) n1 else n1.append("LocalHead")
      if (not(a.number_given) and a.local_head != a.pr_head) finish(n2, "HeadMismatch")
      else {
        val n3 = n2.append("RequiredChecks")
        if (a.ci_gate != "Passed") finish(n3, checkReason(a.ci_gate))
        else {
          val n4 = n3.append("ReviewThreads")
          if (a.threads_total > MAX_REVIEW_THREADS) finish(n4, "TooManyReviewThreads")
          else if (a.threads_unresolved > 0) finish(n4, "UnresolvedReviewThreads")
          else {
            if (a.dry_run) finish(n4, "DryRunPassed")
            else {
              val n5 = n4.append("MergeQueue")
              if (a.merge_queue == "Unreadable") finish(n5, "MergeQueueUnreadable")
              else if (a.merge_queue == "Queued") finish(n5, "AlreadyInMergeQueue")
              else if (a.merge_queue == "Required") {
                val n6 = n5.append("Enqueue")
                val reason =
                  if (a.enqueue == "Queued") "AddedToMergeQueue"
                  else if (a.enqueue == "Rejected") "EnqueueRejected"
                  else "EnqueueUnconfirmed"
                { needs: n6, head: a.pr_head, reason: reason }
              } else {
                val n6 = n5.append("AutoMerge")
                if (a.auto_merge == "Accepted") {
                  val reason =
                    if (a.auto_merged) "MergedByAutoMerge"
                    else if (a.auto_in_queue) "AddedToMergeQueue"
                    else if (a.auto_enabled) "AutoMergeEnabled"
                    else "AutoMergeUnconfirmed"
                  { needs: n6, head: a.pr_head, reason: reason }
                } else {
                  val n7 = n6.append("PlainMerge")
                  val reason =
                    if (a.plain_merge == "Rejected") "MergeRejected"
                    else if (a.plain_merge == "Unconfirmed") "MergeUnconfirmed"
                    else if (a.plain_merge == "Queued") "AddedToMergeQueue"
                    else "Merged"
                  { needs: n7, head: a.pr_head, reason: reason }
                }
              }
            }
          }
        }
      }
    }
  }

  // 理由ごとの結果の語。merge-pr.sh の冒頭の約束の表。
  pure def outcomeOf(reason: str): str =
    if (Set("DryRunPassed", "MergedByAutoMerge", "Merged").contains(reason)) "SUCCESS"
    else if (Set("AddedToMergeQueue", "AlreadyInMergeQueue", "AutoMergeEnabled").contains(reason)) "PARTIAL_SUCCESS"
    else if (reason == "CheckNotFinished(CiGate)") "RETRY"
    else "FAIL"

  // マージの前に通るべき条件。decision と同じ式で書かない。変異が decision に当たったときに、ここが巻き込まれない
  // ようにするため。
  pure def passesBeforeMerge(a: Answers): bool = and {
    a.pull_request == "Open",
    a.number_given or a.local_head == a.pr_head,
    a.ci_gate == "Passed",
    a.threads_total <= MAX_REVIEW_THREADS,
    a.threads_unresolved == 0,
  }

  // 求めた観測と、その答えから、マージを確かめたか。--auto でマージされたか、--auto を拒まれた後の通常のマージで
  // マージされた。
  pure def mergeConfirmed(a: Answers, needs: List[str]): bool = or {
    needs.indices().exists(i => needs[i] == "AutoMerge") and a.auto_merge == "Accepted" and a.auto_merged,
    needs.indices().exists(i => needs[i] == "PlainMerge") and a.plain_merge == "Merged",
  }

  // マージの前の条件を通り、--dry-run でなく、マージの最後の観測の答えが PR はマージキューにあると言っている（マージは
  // まだ終わっていない）。すでにキューにあったか、キューに入れたことを確かめたか、--auto がマージせずにキューに
  // 入れたか、--auto を拒まれた後の通常のマージがキューに入れた。decision の道筋を使わずに答えだけから決める。
  pure def queuedAfterEveryCheck(a: Answers): bool = and {
    passesBeforeMerge(a),
    not(a.dry_run),
    or {
      a.merge_queue == "Queued",
      a.merge_queue == "Required" and a.enqueue == "Queued",
      a.merge_queue == "NotRequired" and a.auto_merge == "Accepted" and not(a.auto_merged) and a.auto_in_queue,
      a.merge_queue == "NotRequired" and a.auto_merge == "Rejected" and a.plain_merge == "Queued",
    },
  }

  pure def asked(needs: List[str], need: str): bool = needs.indices().exists(i => needs[i] == need)

  pure val PULL_REQUESTS = Set("Unreadable", "NotOpen", "Open")
  pure val HEADS = Set("a", "b")
  pure val CHECK_STATES = Set("NotFinished", "Failed", "Passed")
  pure val THREAD_TOTALS = Set(0, 3, 100, 101)
  pure val THREAD_UNRESOLVED = Set(0, 1, 2)
  pure val MERGE_QUEUES = Set("Unreadable", "NotRequired", "Required", "Queued")
  pure val ENQUEUES = Set("Queued", "Rejected", "Unconfirmed")
  pure val AUTO_MERGES = Set("Rejected", "Accepted")
  pure val PLAIN_MERGES = Set("Rejected", "Unconfirmed", "Merged", "Queued")

  pure val NEEDS = Set(
    "PullRequest", "LocalHead", "RequiredChecks", "ReviewThreads",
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
    ci_gate: "NotFinished", threads_total: 0, threads_unresolved: 0,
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

  // passing が true なら、マージの前の答えをすべて通るものから選ぶ。すべての答えを独立に選ぶと、マージの前の検査を
  // すべて通る組はほとんど選ばれず、MBT がキューとマージの経路に届かないため。
  action runMerge = {
    nondet passing = Set(true, false).oneOf()
    nondet dry_run = Set(true, false).oneOf()
    nondet number_given = Set(true, false).oneOf()
    nondet pull_request = (if (passing) Set("Open") else PULL_REQUESTS).oneOf()
    nondet pr_head = HEADS.oneOf()
    nondet local_head = (if (passing) Set(pr_head) else HEADS).oneOf()
    nondet ci_gate = (if (passing) Set("Passed") else CHECK_STATES).oneOf()
    nondet threads_total = (if (passing) THREAD_TOTALS.filter(t => t <= MAX_REVIEW_THREADS) else THREAD_TOTALS).oneOf()
    nondet threads_unresolved = (if (passing) Set(0) else THREAD_UNRESOLVED).oneOf()
    nondet merge_queue = MERGE_QUEUES.oneOf()
    nondet enqueue = ENQUEUES.oneOf()
    nondet auto_merge = AUTO_MERGES.oneOf()
    nondet auto_merged = Set(true, false).oneOf()
    nondet auto_in_queue = Set(true, false).oneOf()
    nondet auto_enabled = Set(true, false).oneOf()
    nondet plain_merge = PLAIN_MERGES.oneOf()
    val a: Answers = {
      dry_run: dry_run, number_given: number_given, pull_request: pull_request, pr_head: pr_head,
      local_head: local_head, ci_gate: ci_gate,
      threads_total: threads_total, threads_unresolved: threads_unresolved,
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
      not(asked(needs, "Enqueue") or asked(needs, "AutoMerge") or asked(needs, "PlainMerge")),
      not(outcome == "SUCCESS" or outcome == "PARTIAL_SUCCESS"),
    }

  // マージかキューへの投入を求めたなら、固定する HEAD は読んだ PR の HEAD と等しい。
  val pinnedHeadIsReadHead =
    (asked(needs, "Enqueue") or asked(needs, "AutoMerge") or asked(needs, "PlainMerge")) implies
      (answers.pull_request == "Open" and pinned_head == answers.pr_head)

  // マージの前の条件を通り、マージの最後の観測が PR はマージキューにあると言うなら、PARTIAL_SUCCESS を返す（#65）。
  val queuedIsPartialSuccess =
    (outcome != "" and queuedAfterEveryCheck(answers)) implies outcome == "PARTIAL_SUCCESS"

  // base にマージキューが無いと読めたときだけ、gh pr merge を使う。キューのある base では gh pr merge は自動マージを
  // 頼み、GitHub が PR をマージできないと見ると、自動マージが付いたままキューに入らずに残るため（#65）。
  val mergeQueueNeverAutoMerges =
    (asked(needs, "AutoMerge") or asked(needs, "PlainMerge")) implies answers.merge_queue == "NotRequired"

  // 求めるのは、まだ観測していないものだけで、観測の種類の数（8）を超えない。呼び出し側のループは止まる。
  val observationLoopStops = and {
    needs.length() <= NEEDS.size(),
    needs.indices().forall(i => needs.indices().forall(j => i != j implies needs[i] != needs[j])),
  }

  val mergeNeedsCiGate =
    (asked(needs, "Enqueue") or asked(needs, "AutoMerge") or asked(needs, "PlainMerge")) implies
      answers.ci_gate == "Passed"

  val mergePrInvariant = and {
    mergeNeedsCiGate,
    successNeedsEveryCheck,
    successNeedsMergeOrDryRun,
    unresolvedThreadNeverMerges,
    pinnedHeadIsReadHead,
    queuedIsPartialSuccess,
    mergeQueueNeverAutoMerges,
    observationLoopStops,
  }
}
