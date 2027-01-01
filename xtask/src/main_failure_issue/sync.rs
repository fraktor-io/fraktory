//! Applies the decision for each finished job of a run to the issues on GitHub.

use std::{
  cmp::Ordering,
  collections::{BTreeMap, BTreeSet},
};

use fraktory_tool_decision::workflow::main_failure_issue::{
  decide, CommitOrder, CompletionOrder, FailureComparison, IssueAction, JobConclusion, JobRun, TrackedIssue,
};

use super::{
  github::{Issue, Job},
  input::Run,
  marker::{EventKind, Record},
};
use crate::ci::step_summary;

/// The state of GitHub as this run has read and changed it.
struct Sync<'a> {
  run: &'a Run,
  dry_run: bool,
  issues: Vec<Issue>,
  /// What each issue records, by its number. Read only when a decision needs it.
  events: BTreeMap<u64, Vec<(EventKind, Record)>>,
  /// Where the commit of the run stands relative to each failed commit.
  commit_orders: BTreeMap<String, CommitOrder>,
}

/// Handles the jobs in turn, and stops at the first error. Running it again skips what is already recorded.
pub(super) fn sync(run: &Run, jobs: &[Job], dry_run: bool) -> Result<(), String> {
  let issues = run.repository.issues()?;
  let commit_orders = BTreeMap::from([(run.sha.clone(), CommitOrder::Same)]);
  let mut sync = Sync { run, dry_run, issues, events: BTreeMap::new(), commit_orders };
  let mode = if dry_run { "（dry-run）" } else { "" };
  step_summary(&format!("## main の失敗の Issue: {} {}{mode}\n\n", run.workflow, run.sha))?;
  let failed: BTreeSet<_> = jobs
    .iter()
    .filter(|job| matches!(job.conclusion, JobConclusion::Failure | JobConclusion::TimedOut))
    .map(|job| job.name.as_str())
    .collect();
  for job in jobs {
    let same_attempt_failed = failed.contains(job.name.as_str());
    let result = sync.handle(job, same_attempt_failed).map_err(|error| format!("ジョブ `{}`: {error}", job.name))?;
    step_summary(&format!("- `{}`（{}）: {result}\n", job.name, job.label))?;
  }
  Ok(())
}

impl Sync<'_> {
  fn handle(&mut self, job: &Job, same_attempt_failed: bool) -> Result<String, String> {
    let record = Record {
      workflow: self.run.workflow.clone(),
      job: job.name.clone(),
      sha: self.run.sha.clone(),
      run_id: self.run.id,
      run_attempt: self.run.attempt,
      completed_at: job.completed_at,
    };
    let tracked = (0..self.issues.len()).map(|index| self.track(index, job, &record)).collect::<Result<Vec<_>, _>>()?;
    let run = JobRun { trigger: self.run.trigger, conclusion: job.conclusion, same_attempt_failed };
    let action = decide(run, &tracked);
    if !self.dry_run {
      self.apply(action, job, &record)?;
    }
    Ok(match action {
      | IssueAction::NoOp => "変更なし".to_owned(),
      | IssueAction::CreateIssue => "Issue を作成".to_owned(),
      | IssueAction::CommentExisting(number) => format!("#{number} に失敗を追記"),
      | IssueAction::CloseIssue(number) => format!("#{number} を終了"),
    })
  }

  /// Compares the issue with the execution. Leaves out what `decide` does not read for the conclusion of the job, such
  /// as the failures of a closed issue, because each one costs API calls.
  fn track(&mut self, index: usize, job: &Job, record: &Record) -> Result<TrackedIssue, String> {
    let Issue { number, open, ref opened_for } = self.issues[index];
    let mut tracked = TrackedIssue {
      number,
      open,
      automated: opened_for.is_some(),
      same_job: opened_for.as_ref().is_some_and(|opened_for| opened_for.is_same_job(record)),
      records_run: false,
      failures: Vec::new(),
    };
    let reads_events = match job.conclusion {
      | JobConclusion::Failure | JobConclusion::TimedOut => true,
      | JobConclusion::Success => open,
      | JobConclusion::Skipped | JobConclusion::Cancelled => false,
    };
    let Some(opened_for) = opened_for.as_ref().filter(|_| tracked.tracks_job() && reads_events) else {
      return Ok(tracked);
    };
    if !self.events.contains_key(&number) {
      let mut events = self.run.repository.events(number, opened_for)?;
      events.push((EventKind::Failure, opened_for.clone()));
      self.events.insert(number, events);
    }
    let failures = || self.events[&number].iter().filter(|(kind, _)| *kind == EventKind::Failure).map(|(_, run)| run);
    tracked.records_run = failures().any(|failure| failure.is_same_execution(record));
    if job.conclusion == JobConclusion::Success {
      let distinct: BTreeSet<_> = failures().map(|failure| (failure.sha.clone(), failure.completed_at)).collect();
      for (sha, completed_at) in distinct {
        let completion_order = match record.completed_at.cmp(&completed_at) {
          | Ordering::Less => CompletionOrder::Earlier,
          | Ordering::Equal => CompletionOrder::Same,
          | Ordering::Greater => CompletionOrder::Later,
        };
        tracked.failures.push(FailureComparison { commit_order: self.commit_order(sha)?, completion_order });
      }
    }
    Ok(tracked)
  }

  fn commit_order(&mut self, failed: String) -> Result<CommitOrder, String> {
    let known = self.commit_orders.get(&failed).copied();
    let order = known.map_or_else(|| self.run.repository.compare(&failed, &self.run.sha), Ok)?;
    self.commit_orders.insert(failed, order);
    Ok(order)
  }

  /// Changes GitHub, and then the state here, which a later job of the same name reads.
  fn apply(&mut self, action: IssueAction, job: &Job, record: &Record) -> Result<(), String> {
    let repository = &self.run.repository;
    match action {
      | IssueAction::NoOp => {},
      | IssueAction::CreateIssue => {
        let lead = "`main` でジョブが失敗したため、自動で作成しました。\n\n\
                    記録したすべての失敗について、より新しいコミットでの成功か、同じコミットで失敗より後に終わった成功を確認すると、自動で閉じます。";
        let title = format!("main の失敗: {} / {}", record.workflow, record.job);
        let number = repository.create_issue(&title, &describe(None, lead, job, record))?;
        self.events.insert(number, vec![(EventKind::Failure, record.clone())]);
        self.issues.push(Issue { number, open: true, opened_for: Some(record.clone()) });
      },
      | IssueAction::CommentExisting(number) => {
        self.comment(number, EventKind::Failure, "`main` で同じジョブがまた失敗しました。", job, record)?;
      },
      | IssueAction::CloseIssue(number) => {
        // The comment is there when an earlier delivery could not close the issue after it.
        let mut events = self.events.get(&number).into_iter().flatten();
        if !events.any(|(kind, past)| *kind == EventKind::Recovery && past.is_same_execution(record)) {
          let lead = "記録したすべての失敗からの回復を確認したため、自動で閉じます。";
          self.comment(number, EventKind::Recovery, lead, job, record)?;
        }
        repository.close(number)?;
        self.issues.iter_mut().filter(|issue| issue.number == number).for_each(|issue| issue.open = false);
      },
    }
    Ok(())
  }

  fn comment(&mut self, number: u64, kind: EventKind, lead: &str, job: &Job, record: &Record) -> Result<(), String> {
    self.run.repository.comment(number, &describe(Some(kind), lead, job, record))?;
    self.events.entry(number).or_default().push((kind, record.clone()));
    Ok(())
  }
}

fn describe(kind: Option<EventKind>, lead: &str, job: &Job, record: &Record) -> String {
  let Record { workflow, job: name, sha, run_id, run_attempt, completed_at } = record;
  let (marker, Job { label, url, .. }) = (record.marker(kind), job);
  let note = if job.unclear_cancellation {
    "\nこのジョブは `cancelled` で終わりましたが、ジョブの注釈から取り消しの理由を分類できませんでした。\
     時間切れを見落とさないように、失敗として扱います。理由は実行のページで確かめてください。\n"
  } else {
    ""
  };
  format!(
    "{marker}\n\n{lead}\n\n\
     - ワークフロー: `{workflow}`\n\
     - ジョブ: `{name}`\n\
     - 結果: `{label}`\n\
     - コミット: {sha}\n\
     - 実行: {url}（ID {run_id}、試行 {run_attempt}）\n\
     - 完了: {completed_at}\n{note}"
  )
}
