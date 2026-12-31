// main の失敗を Issue にする判断（#199）の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/workflow/main_failure_issue、
// MBT の driver は crates/fraktory-tool-decision/tests/main_failure_issue_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/MainFailureIssue.lean にある。
module main_failure_issue {
  // order は、実行のコミットを、Issue に記録した最も新しい失敗のコミットと比べた結果。
  type Issue = { number: int, open: bool, automated: bool, same_job: bool, records_run: bool, order: str }
  type Listing = { monitored: int, ignored: int, has_reason: bool }

  pure val TRIGGERS = Set("MainPush", "Schedule", "Other")
  pure val CONCLUSIONS = Set("Failure", "TimedOut", "Success", "Skipped", "Cancelled")
  pure val ORDERS = Set("Older", "Same", "Newer", "Diverged")

  pure def tracksJob(issue: Issue): bool = issue.automated and issue.same_job

  // 一覧は最大2件なので、先頭と末尾の1件ずつを順に見る。
  pure def reportFailure(issues: List[Issue]): { kind: str, issue: int } = {
    val tracked = issues.select(issue => tracksJob(issue))
    val opened = tracked.select(issue => issue.open)
    if (tracked.indices().exists(i => tracked[i].records_run)) { kind: "NoOp", issue: 0 }
    else if (opened.length() > 0) { kind: "CommentExisting", issue: opened[opened.length() - 1].number }
    else { kind: "CreateIssue", issue: 0 }
  }

  pure def closeRecovered(issues: List[Issue]): { kind: str, issue: int } = {
    val recovered = issues.select(issue => and {
      tracksJob(issue),
      issue.open,
      Set("Same", "Newer").contains(issue.order),
    })
    if (recovered.length() > 0) { kind: "CloseIssue", issue: recovered[0].number }
    else { kind: "NoOp", issue: 0 }
  }

  pure def decide(trigger: str, conclusion: str, issues: List[Issue]): { kind: str, issue: int } =
    if (not(Set("MainPush", "Schedule").contains(trigger))) { kind: "NoOp", issue: 0 }
    else if (Set("Failure", "TimedOut").contains(conclusion)) reportFailure(issues)
    else if (conclusion == "Success") closeRecovered(issues)
    else { kind: "NoOp", issue: 0 }

  pure def listingFault(listing: Listing): str =
    if (listing.monitored + listing.ignored == 0) "Unclassified"
    else if (listing.monitored + listing.ignored > 1) "Duplicated"
    else if (listing.ignored == 1 and not(listing.has_reason)) "MissingReason"
    else ""

  // 最初の不備の種類と位置。不備がなければ種類は Valid、位置は -1。
  pure def validate(listings: List[Listing]): { verdict: str, index: int } = {
    val faults = listings.indices().filter(i => listingFault(listings[i]) != "")
    if (faults == Set()) { verdict: "Valid", index: -1 }
    else {
      val index = if (faults.contains(0)) 0 else 1
      { verdict: listingFault(listings[index]), index: index }
    }
  }

  var run_trigger: str
  var run_conclusion: str
  var run_issues: List[Issue]
  var action_kind: str
  var action_issue: int

  var registry_listings: List[Listing]
  var registry_verdict: str
  var registry_index: int

  action init = all {
    run_trigger' = "",
    run_conclusion' = "",
    run_issues' = List(),
    action_kind' = "",
    action_issue' = 0,
    registry_listings' = List(),
    registry_verdict' = "",
    registry_index' = -1,
  }

  action decideIssue = {
    nondet trigger = TRIGGERS.oneOf()
    nondet conclusion = CONCLUSIONS.oneOf()
    nondet count = 0.to(2).oneOf()
    nondet open1 = Bool.oneOf()
    nondet automated1 = Bool.oneOf()
    nondet same_job1 = Bool.oneOf()
    nondet records_run1 = Bool.oneOf()
    nondet order1 = ORDERS.oneOf()
    nondet open2 = Bool.oneOf()
    nondet automated2 = Bool.oneOf()
    nondet same_job2 = Bool.oneOf()
    nondet records_run2 = Bool.oneOf()
    nondet order2 = ORDERS.oneOf()
    val issues = List(
      { number: 11, open: open1, automated: automated1, same_job: same_job1, records_run: records_run1, order: order1 },
      { number: 22, open: open2, automated: automated2, same_job: same_job2, records_run: records_run2, order: order2 },
    ).slice(0, count)
    val result = decide(trigger, conclusion, issues)
    all {
      run_trigger' = trigger,
      run_conclusion' = conclusion,
      run_issues' = issues,
      action_kind' = result.kind,
      action_issue' = result.issue,
      registry_listings' = registry_listings,
      registry_verdict' = registry_verdict,
      registry_index' = registry_index,
    }
  }

  action checkRegistry = {
    nondet files = 0.to(2).oneOf()
    nondet monitored1 = 0.to(2).oneOf()
    nondet ignored1 = 0.to(2).oneOf()
    nondet has_reason1 = Bool.oneOf()
    nondet monitored2 = 0.to(2).oneOf()
    nondet ignored2 = 0.to(2).oneOf()
    nondet has_reason2 = Bool.oneOf()
    val listings = List(
      { monitored: monitored1, ignored: ignored1, has_reason: has_reason1 },
      { monitored: monitored2, ignored: ignored2, has_reason: has_reason2 },
    ).slice(0, files)
    val result = validate(listings)
    all {
      registry_listings' = listings,
      registry_verdict' = result.verdict,
      registry_index' = result.index,
      run_trigger' = run_trigger,
      run_conclusion' = run_conclusion,
      run_issues' = run_issues,
      action_kind' = action_kind,
      action_issue' = action_issue,
    }
  }

  action step = any { decideIssue, checkRegistry }

  // ---------- 不変条件 ----------

  val onMain = run_trigger == "MainPush" or run_trigger == "Schedule"
  val failed = onMain and (run_conclusion == "Failure" or run_conclusion == "TimedOut")
  val recorded = run_issues.indices().exists(i =>
    run_issues[i].automated and run_issues[i].same_job and run_issues[i].records_run)
  val hasOpen = run_issues.indices().exists(i =>
    run_issues[i].automated and run_issues[i].same_job and run_issues[i].open)

  // 記録のない失敗は、開いた自動の Issue がないときに限り、新しい Issue にする。
  val createsOnlyWithoutOpenIssue =
    action_kind == "CreateIssue" iff (failed and not(recorded) and not(hasOpen))

  // 記録のない失敗は、開いた自動の Issue があるときに限り、追記にする。
  val commentsOnOpenIssue =
    action_kind == "CommentExisting" iff (failed and not(recorded) and hasOpen)

  // 追記と終了の相手は、同じジョブの、開いた、自動の Issue だけ。人が作った Issue には触れない。
  val touchesOnlyOpenAutomatedIssue =
    Set("CommentExisting", "CloseIssue").contains(action_kind) implies run_issues.indices().exists(i => and {
      run_issues[i].number == action_issue,
      run_issues[i].automated,
      run_issues[i].same_job,
      run_issues[i].open,
    })

  // main の成功で、同じか新しいコミットのときに限り閉じる。
  val closesOnlyRecovered =
    action_kind == "CloseIssue" implies and {
      onMain,
      run_conclusion == "Success",
      run_issues.indices().exists(i =>
        run_issues[i].number == action_issue and
          (run_issues[i].order == "Same" or run_issues[i].order == "Newer")),
    }

  // 閉じられる自動の Issue があれば、main の成功で必ず閉じる。
  val recoveryCloses =
    (onMain and run_conclusion == "Success" and run_issues.indices().exists(i => and {
      run_issues[i].automated,
      run_issues[i].same_job,
      run_issues[i].open,
      run_issues[i].order == "Same" or run_issues[i].order == "Newer",
    })) implies action_kind == "CloseIssue"

  // 飛ばされたジョブと取り消されたジョブ、main の push と定期実行のほかでは、何もしない。
  val ignoredRunsDoNothing =
    (run_trigger == "Other" or run_conclusion == "Skipped" or run_conclusion == "Cancelled") implies
      action_kind == "NoOp"

  // 受け入れるのは、どのファイルも、見る一覧に1回か、理由つきで見ない一覧に1回だけあるとき。
  val registryAcceptsOnlyClassified =
    registry_verdict != "" implies
      (registry_verdict == "Valid" iff registry_listings.indices().forall(i =>
        (registry_listings[i].monitored == 1 and registry_listings[i].ignored == 0) or
          (registry_listings[i].monitored == 0 and registry_listings[i].ignored == 1 and
            registry_listings[i].has_reason)))

  // 拒否の種類は、指したファイルの不備と一致する。
  val registryNamesTheFault =
    Set("Unclassified", "Duplicated", "MissingReason").contains(registry_verdict) implies
      registry_listings.indices().exists(i => i == registry_index and {
        val total = registry_listings[i].monitored + registry_listings[i].ignored
        if (registry_verdict == "Unclassified") total == 0
        else if (registry_verdict == "Duplicated") total > 1
        else registry_listings[i].ignored == 1 and total == 1 and not(registry_listings[i].has_reason)
      })

  val mainFailureIssueInvariant = and {
    createsOnlyWithoutOpenIssue,
    commentsOnOpenIssue,
    touchesOnlyOpenAutomatedIssue,
    closesOnlyRecovered,
    recoveryCloses,
    ignoredRunsDoNothing,
    registryAcceptsOnlyClassified,
    registryNamesTheFault,
  }
}
