// main の失敗を Issue にする判断（#199）の参照モデル。
// 判断の Rust は crates/fraktory-tool-decision/src/workflow/main_failure_issue、
// MBT の driver は crates/fraktory-tool-decision/tests/main_failure_issue_mbt.rs、
// Lean の証明は verification/lean/FraktoryVerification/Tooling/MainFailureIssue.lean にある。
module main_failure_issue {
  // 終わったジョブを、Issue に記録した失敗1件と比べた結果。commit_order は、実行のコミットを失敗のコミットと比べる。
  // completion_order は、ジョブの完了の時刻（completed_at）を、失敗したジョブの完了の時刻と比べる。
  type FailureComparison = { commit_order: str, completion_order: str }
  // failures は、Issue に記録したすべての失敗との比較。
  type Issue = {
    number: int, open: bool, automated: bool, same_job: bool, records_run: bool, failures: List[FailureComparison]
  }
  type Listing = { monitored: int, ignored: int, has_reason: bool }

  pure val TRIGGERS = Set("MainPush", "Schedule", "Other")
  pure val CONCLUSIONS = Set("Failure", "TimedOut", "Success", "Skipped", "Cancelled")
  pure val COMMIT_ORDERS = Set("Older", "Same", "Newer", "Diverged")
  pure val COMPLETION_ORDERS = Set("Earlier", "Same", "Later")
  pure val COMPARISONS = tuples(COMMIT_ORDERS, COMPLETION_ORDERS).map(((commit, completion)) =>
    { commit_order: commit, completion_order: completion })

  pure def tracksJob(issue: Issue): bool = issue.automated and issue.same_job

  // 新しいコミットの成功か、同じコミットの、失敗より後に終わった成功だけが、失敗がなくなったことを示す。
  // 一部だけの再実行と、通知の再配送は、失敗より前に終わった成功をもう一度届ける。
  pure def recovers(failure: FailureComparison): bool = or {
    failure.commit_order == "Newer",
    failure.commit_order == "Same" and failure.completion_order == "Later",
  }

  // 記録した失敗が1件もなければ、回復とは扱わない。
  pure def allFailuresRecovered(failures: List[FailureComparison]): bool =
    failures.length() > 0 and failures.indices().forall(i => recovers(failures[i]))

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
      allFailuresRecovered(issue.failures),
    })
    if (recovered.length() > 0) { kind: "CloseIssue", issue: recovered[0].number }
    else { kind: "NoOp", issue: 0 }
  }

  // same_attempt_failed は、同じ試行の同じ名前のジョブ（自分を含む）に、失敗か時間切れがあるか。
  // あれば、成功でも閉じない。同じ名前のジョブは互いに見分けられず、並び順からはどちらが新しいか分からないため。
  pure def decide(trigger: str, conclusion: str, same_attempt_failed: bool, issues: List[Issue]):
      { kind: str, issue: int } =
    if (not(Set("MainPush", "Schedule").contains(trigger))) { kind: "NoOp", issue: 0 }
    else if (Set("Failure", "TimedOut").contains(conclusion)) reportFailure(issues)
    else if (conclusion == "Success" and not(same_attempt_failed)) closeRecovered(issues)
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
  var run_same_attempt_failed: bool
  var run_issues: List[Issue]
  var action_kind: str
  var action_issue: int

  var aggregate_failures: List[FailureComparison]
  var aggregate_recovered: bool

  var registry_listings: List[Listing]
  var registry_verdict: str
  var registry_index: int

  action init = all {
    run_trigger' = "",
    run_conclusion' = "",
    run_same_attempt_failed' = false,
    run_issues' = List(),
    action_kind' = "",
    action_issue' = 0,
    aggregate_failures' = List(),
    aggregate_recovered' = false,
    registry_listings' = List(),
    registry_verdict' = "",
    registry_index' = -1,
  }

  action decideIssue = {
    // 閉じる場面は一様に選ぶとまれで、固定の種の MBT にほとんど現れない。closing が真のときは、main の成功と、閉じる相手になる Issue に絞る。
    // same_attempt_failed は絞らないので、閉じる場面と、同じ名前の失敗があるために閉じない場面が、半分ずつ現れる。
    // 偽のときはすべての値から選ぶので、Apalache が調べる組み合わせは減らない。
    nondet closing = Bool.oneOf()
    val flags = if (closing) Set(true) else Bool
    nondet trigger = (if (closing) Set("MainPush", "Schedule") else TRIGGERS).oneOf()
    nondet conclusion = (if (closing) Set("Success") else CONCLUSIONS).oneOf()
    nondet same_attempt_failed = Bool.oneOf()
    nondet count = 0.to(2).oneOf()
    nondet open1 = flags.oneOf()
    nondet automated1 = flags.oneOf()
    nondet same_job1 = flags.oneOf()
    nondet records_run1 = Bool.oneOf()
    nondet recorded1 = 0.to(2).oneOf()
    nondet first1 = COMPARISONS.oneOf()
    nondet second1 = COMPARISONS.oneOf()
    nondet open2 = flags.oneOf()
    nondet automated2 = flags.oneOf()
    nondet same_job2 = flags.oneOf()
    nondet records_run2 = Bool.oneOf()
    nondet recorded2 = 0.to(2).oneOf()
    nondet first2 = COMPARISONS.oneOf()
    nondet second2 = COMPARISONS.oneOf()
    val issues = List(
      {
        number: 11, open: open1, automated: automated1, same_job: same_job1, records_run: records_run1,
        failures: List(first1, second1).slice(0, recorded1),
      },
      {
        number: 22, open: open2, automated: automated2, same_job: same_job2, records_run: records_run2,
        failures: List(first2, second2).slice(0, recorded2),
      },
    ).slice(0, count)
    val result = decide(trigger, conclusion, same_attempt_failed, issues)
    all {
      run_trigger' = trigger,
      run_conclusion' = conclusion,
      run_same_attempt_failed' = same_attempt_failed,
      run_issues' = issues,
      action_kind' = result.kind,
      action_issue' = result.issue,
      aggregate_failures' = aggregate_failures,
      aggregate_recovered' = aggregate_recovered,
      registry_listings' = registry_listings,
      registry_verdict' = registry_verdict,
      registry_index' = registry_index,
    }
  }

  action aggregateFailures = {
    nondet recorded = 0.to(2).oneOf()
    nondet first = COMPARISONS.oneOf()
    nondet second = COMPARISONS.oneOf()
    val failures = List(first, second).slice(0, recorded)
    all {
      aggregate_failures' = failures,
      aggregate_recovered' = allFailuresRecovered(failures),
      run_trigger' = run_trigger,
      run_conclusion' = run_conclusion,
      run_same_attempt_failed' = run_same_attempt_failed,
      run_issues' = run_issues,
      action_kind' = action_kind,
      action_issue' = action_issue,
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
      run_same_attempt_failed' = run_same_attempt_failed,
      run_issues' = run_issues,
      action_kind' = action_kind,
      action_issue' = action_issue,
      aggregate_failures' = aggregate_failures,
      aggregate_recovered' = aggregate_recovered,
    }
  }

  action step = any { decideIssue, aggregateFailures, checkRegistry }

  // ---------- 不変条件 ----------

  // 回復を示す比較の全部。判断の recovers とは別に書き下し、判断の側だけが変わったら食い違うようにする。
  pure val RECOVERED = Set(
    { commit_order: "Newer", completion_order: "Earlier" },
    { commit_order: "Newer", completion_order: "Same" },
    { commit_order: "Newer", completion_order: "Later" },
    { commit_order: "Same", completion_order: "Later" },
  )
  pure def onlyRecovered(failures: List[FailureComparison]): bool = and {
    failures.length() != 0,
    not(failures.indices().exists(i => not(RECOVERED.contains(failures[i])))),
  }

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

  // main の成功で、同じ試行の同じ名前のジョブに失敗がなく、記録したすべての失敗がなくなったときに限り閉じる。
  val closesOnlyRecovered =
    action_kind == "CloseIssue" implies and {
      onMain,
      run_conclusion == "Success",
      not(run_same_attempt_failed),
      run_issues.indices().exists(i =>
        run_issues[i].number == action_issue and
          onlyRecovered(run_issues[i].failures)),
    }

  // 記録したすべての失敗がなくなった、開いた自動の Issue があれば、同じ試行に同じ名前の失敗のない main の成功で必ず閉じる。
  val recoveryCloses =
    (onMain and run_conclusion == "Success" and not(run_same_attempt_failed) and run_issues.indices().exists(i => and {
      run_issues[i].automated,
      run_issues[i].same_job,
      run_issues[i].open,
      onlyRecovered(run_issues[i].failures),
    })) implies action_kind == "CloseIssue"

  // 同じ試行の同じ名前のジョブに失敗か時間切れがあれば、成功では何もしない。
  val sameAttemptFailureBlocksRecovery =
    (run_conclusion == "Success" and run_same_attempt_failed) implies action_kind == "NoOp"

  // 記録した失敗が1件以上あり、そのどれもがなくなったときに限り、全部なくなったと扱う。
  val aggregatedRecoversIffAllRecover = aggregate_recovered iff onlyRecovered(aggregate_failures)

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
    sameAttemptFailureBlocksRecovery,
    aggregatedRecoversIffAllRecover,
    ignoredRunsDoNothing,
    registryAcceptsOnlyClassified,
    registryNamesTheFault,
  }
}
