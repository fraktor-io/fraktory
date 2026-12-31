//! Integration tests of GitHub Actions workflow guardrails, runner routing, permissions, and Quint workflow model
//! partitioning.

use std::{
  fs,
  path::{Path, PathBuf},
};

fn root() -> PathBuf {
  Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("xtask is in the repository").to_path_buf()
}

#[test]
fn main_pr_ci_and_ci_declare_pull_requests_read_and_lean_gate_sentinel() {
  let main_pr_ci = fs::read_to_string(root().join(".github/workflows/main-pr-ci.yml")).expect("main-pr-ci.yml");
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).expect("ci.yml");

  assert!(
    main_pr_ci.contains("contents: read\n      pull-requests: read"),
    "main-pr-ci.yml jobs.ci.permissions must include pull-requests: read"
  );
  assert!(
    ci.contains("permissions:\n  contents: read\n  pull-requests: read"),
    "ci.yml permissions must include pull-requests: read"
  );
  assert!(
    ci.contains("check-result: ${{ steps.lean_gate.outcome }}"),
    "ci.yml lean job must export steps.lean_gate.outcome"
  );
  assert!(ci.contains("id: lean_gate"), "ci.yml lean job must contain the final lean_gate sentinel step");
}

/// Checks a GitHub Actions YAML document for duplicate mapping keys at the same indentation level.
fn find_duplicate_yaml_keys(text: &str) -> Vec<(usize, String)> {
  let mut duplicates = Vec::new();
  // Stack of (indent, keys_seen_in_current_mapping).
  let mut stack: Vec<(usize, Vec<String>)> = Vec::new();
  let mut block_scalar_indent: Option<usize> = None;

  for (idx, raw_line) in text.lines().enumerate() {
    let trimmed = raw_line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
      continue;
    }
    let indent = raw_line.bytes().take_while(|&b| b == b' ').count();
    if let Some(scalar_indent) = block_scalar_indent {
      if indent > scalar_indent {
        continue;
      }
      block_scalar_indent = None;
    }

    // Sequence item `- ...` starts a fresh mapping scope at its content indent.
    let (effective_indent, content) = if let Some(rest) = trimmed.strip_prefix("- ") {
      let item_indent = indent + 2;
      while stack.last().is_some_and(|&(lvl, _)| lvl >= item_indent) {
        stack.pop();
      }
      (item_indent, rest.trim_start())
    } else if trimmed == "-" {
      while stack.last().is_some_and(|&(lvl, _)| lvl > indent) {
        stack.pop();
      }
      continue;
    } else {
      while stack.last().is_some_and(|&(lvl, _)| lvl > indent) {
        stack.pop();
      }
      (indent, trimmed)
    };

    // Extract mapping key before `:` (ignore quoted strings or lines without a key separator).
    let Some((key_raw, value_raw)) = content.split_once(':') else {
      continue;
    };
    let key = key_raw.trim();
    let value = value_raw.trim();
    if key.is_empty()
      || key.starts_with('\'')
      || key.starts_with('"')
      || (!value.is_empty() && !value_raw.starts_with(' '))
    {
      continue;
    }

    if stack.last().is_none_or(|&(lvl, _)| lvl < effective_indent) {
      stack.push((effective_indent, Vec::new()));
    }
    if let Some((_, keys)) = stack.last_mut() {
      if keys.iter().any(|existing| existing == key) {
        duplicates.push((idx + 1, key.to_owned()));
      } else {
        keys.push(key.to_owned());
      }
    }

    if matches!(value, "|" | "|-" | "|+" | ">" | ">-" | ">+") {
      block_scalar_indent = Some(effective_indent);
    }
  }
  duplicates
}

#[test]
fn workflow_yaml_files_have_no_duplicate_mapping_keys() {
  // Negative control: duplicate `fetch-depth: 0` must be caught.
  let broken = "jobs:\n  lean:\n    steps:\n      - uses: actions/checkout@v6\n        with:\n          fetch-depth: 0\n          fetch-depth: 0\n";
  assert_eq!(find_duplicate_yaml_keys(broken), vec![(7, "fetch-depth".to_owned())]);

  let workflows_dir = root().join(".github/workflows");
  let mut checked = 0usize;
  for entry in fs::read_dir(&workflows_dir).expect("read .github/workflows") {
    let path = entry.expect("entry").path();
    if path.extension().is_some_and(|ext| ext == "yml" || ext == "yaml") {
      let text = fs::read_to_string(&path).expect("read workflow");
      let dups = find_duplicate_yaml_keys(&text);
      assert!(dups.is_empty(), "{} has duplicate YAML keys: {dups:?}", path.display());
      checked += 1;
    }
  }
  assert!(checked >= 4, "expected to check workflow files, got {checked}");
}

/// Returns true only when `lines` (a job body) declares an active, uncommented `pull-requests: read`
/// entry inside its `permissions:` mapping.
fn job_grants_pull_requests_read(lines: &[&str]) -> bool {
  let mut perm_indent: Option<usize> = None;
  for raw_line in lines {
    let trimmed = raw_line.trim();
    if trimmed.is_empty() || trimmed.starts_with('#') {
      continue;
    }
    let indent = raw_line.bytes().take_while(|&b| b == b' ').count();
    let without_comment = trimmed.split('#').next().unwrap_or("").trim();
    if let Some(p_indent) = perm_indent {
      if indent <= p_indent {
        perm_indent = None;
      } else if let Some((k, v)) = without_comment.split_once(':') {
        if k.trim() == "pull-requests" && v.trim() == "read" {
          return true;
        }
      }
    }
    if perm_indent.is_none() && without_comment == "permissions:" {
      perm_indent = Some(indent);
    }
  }
  false
}

#[test]
fn all_callers_of_ci_reusable_workflow_grant_pull_requests_read() {
  // Negative controls: commented-out lines or entries outside `permissions:` must be rejected.
  assert!(!job_grants_pull_requests_read(&[
    "    permissions:",
    "      contents: read",
    "      # pull-requests: read",
    "    uses: ./.github/workflows/ci.yml",
  ]));
  assert!(!job_grants_pull_requests_read(&[
    "    env:",
    "      pull-requests: read",
    "    permissions:",
    "      contents: read",
    "    uses: ./.github/workflows/ci.yml",
  ]));
  assert!(job_grants_pull_requests_read(&[
    "    permissions:",
    "      contents: read",
    "      pull-requests: read # needed for merge_group",
    "    uses: ./.github/workflows/ci.yml",
  ]));

  let workflows_dir = root().join(".github/workflows");
  let mut callers = Vec::new();

  for entry in fs::read_dir(&workflows_dir).expect("read .github/workflows") {
    let path = entry.expect("entry").path();
    if !path.extension().is_some_and(|ext| ext == "yml" || ext == "yaml") {
      continue;
    }
    let text = fs::read_to_string(&path).expect("read workflow");
    let mut in_jobs = false;
    let mut current_job: Option<String> = None;
    let mut job_lines: Vec<&str> = Vec::new();

    let mut check_job = |job_name: &str, lines: &[&str]| {
      if lines.iter().any(|l| l.trim() == "uses: ./.github/workflows/ci.yml") {
        assert!(
          job_grants_pull_requests_read(lines),
          "{} job `{job_name}` calls ./.github/workflows/ci.yml without active `pull-requests: read` permission",
          path.display()
        );
        callers.push(format!("{}:{job_name}", path.file_name().unwrap().to_string_lossy()));
      }
    };

    for line in text.lines() {
      if line == "jobs:" {
        in_jobs = true;
        continue;
      }
      if !in_jobs {
        continue;
      }
      if !line.starts_with(' ') && !line.trim().is_empty() && !line.trim_start().starts_with('#') {
        if let Some(job) = current_job.take() {
          check_job(&job, &job_lines);
          job_lines.clear();
        }
        in_jobs = false;
        continue;
      }
      if line.starts_with("  ")
        && !line.starts_with("   ")
        && line.trim_end().ends_with(':')
        && !line.trim_start().starts_with('#')
      {
        if let Some(job) = current_job.take() {
          check_job(&job, &job_lines);
          job_lines.clear();
        }
        current_job = Some(line.trim().trim_end_matches(':').to_owned());
      } else if current_job.is_some() {
        job_lines.push(line);
      }
    }
    if let Some(job) = current_job.take() {
      check_job(&job, &job_lines);
    }
  }

  callers.sort();
  assert_eq!(
    callers,
    vec!["lean-cache-keepalive.yml:lean", "main-pr-ci.yml:ci", "verification-weekly.yml:required",],
    "unexpected callers of ./.github/workflows/ci.yml"
  );
}

fn check_main_pr_ci_guardrails(yaml: &str) -> Result<(), String> {
  if !yaml
    .contains("format('main-pr-ci-merge-group-{0}-attempt-{1}', github.event.merge_group.head_sha, github.run_attempt)")
  {
    return Err("main-pr-ci.yml must isolate merge_group concurrency by head_sha and run_attempt".to_owned());
  }
  if !yaml
    .contains("cancel-in-progress: ${{ github.event_name == 'pull_request' && github.event.action == 'synchronize' }}")
  {
    return Err("main-pr-ci.yml cancel-in-progress must be restricted to pull_request synchronize".to_owned());
  }
  if !yaml.contains("name: Fraktory CI Gate") {
    return Err("main-pr-ci.yml must preserve Fraktory CI Gate".to_owned());
  }
  Ok(())
}

fn extract_job_block(yaml: &str, job_name: &str) -> Result<String, String> {
  let header = format!("  {job_name}:");
  let body: String = yaml
    .lines()
    .skip_while(|line| *line != header)
    .skip(1)
    .take_while(|line| line.starts_with("    ") || line.trim().is_empty())
    .collect::<Vec<_>>()
    .join("\n");
  if body.is_empty() {
    return Err(format!("missing job `{job_name}`"));
  }
  Ok(body)
}

fn check_weekly_yml_guardrails(yaml: &str) -> Result<(), String> {
  if yaml.contains("mutations-attractor") || yaml.contains("mutations-tooling") {
    return Err("verification-weekly.yml must not contain legacy mutations-attractor or mutations-tooling".to_owned());
  }
  let plan = extract_job_block(yaml, "mutations-plan")?;
  for required in [
    "needs: changes",
    "if: ${{ needs.changes.outputs.run == 'true' && github.event_name == 'schedule' }}",
    "matrix: ${{ steps.plan.outputs.matrix }}",
    "shard-count: ${{ steps.plan.outputs.shard-count }}",
    "QUINT_MUTATION_SHARDS: ${{ vars.QUINT_MUTATION_SHARDS }}",
    "cargo xtask mutate-model-plan --shards \"$QUINT_MUTATION_SHARDS\" --github-output",
  ] {
    if !plan.contains(required) {
      return Err(format!("verification-weekly.yml job `mutations-plan` missing `{required}`"));
    }
  }
  let mutations = extract_job_block(yaml, "mutations")?;
  for required in [
    "needs: [changes, mutations-plan]",
    "if: ${{ needs.changes.outputs.run == 'true' && github.event_name == 'schedule' }}",
    "fail-fast: false",
    "matrix: ${{ fromJSON(needs.mutations-plan.outputs.matrix) }}",
    "SHARD_INDEX: ${{ matrix.shard }}",
    "SHARD_COUNT: ${{ needs.mutations-plan.outputs.shard-count }}",
    "cargo xtask mutate-model --shard \"$SHARD_INDEX/$SHARD_COUNT\"",
  ] {
    if !mutations.contains(required) {
      return Err(format!("verification-weekly.yml job `mutations` missing `{required}`"));
    }
  }
  let report = extract_job_block(yaml, "report")?;
  for required in [
    "needs: [changes, model, veil, mutations-plan, mutations, lean-from-scratch]",
    "if: ${{ github.event_name == 'schedule' && !cancelled() && (contains(needs.*.result, 'failure') || contains(needs.*.result, 'cancelled')) }}",
    "NEEDS_JSON: ${{ toJSON(needs) }}",
    "run: cargo xtask weekly-issue",
  ] {
    if !report.contains(required) {
      return Err(format!("verification-weekly.yml job `report` missing `{required}`"));
    }
  }
  Ok(())
}

fn check_ci_yml_guardrails(yaml: &str) -> Result<(), String> {
  if !yaml.contains("github.workflow == 'CI' && github.event_name == 'push' && github.ref == 'refs/heads/main'")
    || !yaml.contains("'ci-push-main'")
  {
    return Err("ci.yml must serialize push: main under github.workflow == 'CI' guard".to_owned());
  }
  if !yaml.contains(
    "cancel-in-progress: ${{ github.workflow == 'CI' && github.event_name == 'pull_request' && github.event.action == 'synchronize' }}",
  ) {
    return Err("ci.yml cancel-in-progress must require github.workflow == 'CI' && pull_request synchronize".to_owned());
  }
  if !yaml.contains("timeout-minutes: 18") || !yaml.contains("CHECK_TIMEOUT_MINUTES: 18") {
    return Err("ci.yml check job must set timeout-minutes: 18 and CHECK_TIMEOUT_MINUTES: 18".to_owned());
  }
  let mut quint = yaml
    .lines()
    .skip_while(|line| *line != "  quint:")
    .skip(1)
    .take_while(|line| line.starts_with("    ") || line.trim().is_empty());
  if !quint.clone().any(|line| line == "    timeout-minutes: 25")
    || !quint.any(|line| line == "      QUINT_TIMEOUT_MINUTES: 25")
  {
    return Err("ci.yml quint job must set timeout-minutes: 25 and QUINT_TIMEOUT_MINUTES: 25".to_owned());
  }
  if !yaml.contains("timeout-minutes: 35") || !yaml.contains("VEIL_TIMEOUT_MINUTES: 35") {
    return Err("ci.yml veil job must set timeout-minutes: 35 and VEIL_TIMEOUT_MINUTES: 35".to_owned());
  }
  if !yaml.contains("timeout-minutes: 45") || !yaml.contains("QNT_MUTANTS_TIMEOUT_MINUTES: 45") {
    return Err("ci.yml qnt-mutants job must set timeout-minutes: 45 and QNT_MUTANTS_TIMEOUT_MINUTES: 45".to_owned());
  }
  for required in [
    "workflow_dispatch:",
    "cargo check --locked -p fraktory-domain -p fraktory-dot -p fraktory-tool-decision -p quint-lean --target thumbv7em-none-eabi --no-default-features",
    "cargo xtask syn-check-guard",
    "cargo xtask ci-time-margin check",
    "cargo xtask ci-time-margin quint",
    "cargo xtask ci-time-margin veil",
    "cargo xtask ci-time-margin qnt-mutants",
    "cargo xtask ci-time-margin aislop",
    "cargo xtask ci-time-margin lean",
    "cargo xtask veil-changes",
    "cargo xtask veil-check",
    "cargo xtask mutate-model-plan --shards \"$QUINT_MUTATION_SHARDS\" --github-output",
    "QUINT_MUTATION_SHARDS: ${{ vars.QUINT_MUTATION_SHARDS }}",
    "matrix: ${{ fromJSON(needs.qnt-mutants-plan.outputs.matrix) }}",
    "cargo xtask mutate-model --shard \"$SHARD_INDEX/$SHARD_COUNT\"",
    "cargo xtask mutate-model-gate \"$PLAN_RESULT\" \"$SHARD_COUNT\" \"$SHARDS_RESULT\"",
    "prefix-key: \"v1-check\"",
    "prefix-key: \"v1-quint\"",
    "prefix-key: \"v1-veil\"",
    "prefix-key: \"v1-qnt-mutants\"",
    "path: ${{ runner.temp }}/lean-diagnostics/*.log",
    "retention-days: 7",
    "steps.checkout.outcome == 'success'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'check'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'quint'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'veil'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'aislop'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'lean'",
    "github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'qnt-mutants'",
    "!inputs.lean-only && github.event_name != 'pull_request' && github.event_name != 'merge_group' && (github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'qnt-mutants')",
    "!cancelled() && !inputs.lean-only && github.event_name != 'pull_request' && github.event_name != 'merge_group' && (github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'qnt-mutants')",
  ] {
    if !yaml.contains(required) {
      return Err(format!("ci.yml is missing required Wave 7 guardrail: {required}"));
    }
  }
  if yaml.contains("apalache-${{ runner.os }}-${{ hashFiles('mise.toml') }}") {
    return Err("ci.yml apalache cache key must not depend on hashFiles('mise.toml')".to_owned());
  }
  let apalache_key = "key: apalache-${{ runner.os }}-${{ runner.arch }}-${{ steps.quint.outputs.version }}";
  for job_name in ["quint", "qnt-mutants"] {
    let body = extract_job_block(yaml, job_name)?;
    if !body.contains("id: quint\n")
      || !body.contains("version=$(mise exec -- quint --version | tr -d '\\r\\n')")
      || !body.contains("printf 'version=%s\\n' \"$version\" >> \"$GITHUB_OUTPUT\"")
    {
      return Err(format!("ci.yml job `{job_name}` must resolve and export steps.quint.outputs.version"));
    }
    if !body.contains("id: apalache_cache\n") || !body.contains(apalache_key) {
      return Err(format!("ci.yml job `{job_name}` must restore apalache_cache with `{apalache_key}`"));
    }
    if !body.contains("key: ${{ steps.apalache_cache.outputs.cache-primary-key }}") {
      return Err(format!(
        "ci.yml job `{job_name}` must save apalache_cache with steps.apalache_cache.outputs.cache-primary-key"
      ));
    }
  }

  // Per-job wiring checks for dynamic sharding pipeline (qnt-mutants-plan -> qnt-mutants -> qnt-mutants-gate).
  let plan_if = "if: ${{ !inputs.lean-only && github.event_name != 'pull_request' && github.event_name != 'merge_group' && (github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'qnt-mutants') }}";
  let plan = extract_job_block(yaml, "qnt-mutants-plan")?;
  for required in [
    plan_if,
    "matrix: ${{ steps.plan.outputs.matrix }}",
    "shard-count: ${{ steps.plan.outputs.shard-count }}",
    "QUINT_MUTATION_SHARDS: ${{ vars.QUINT_MUTATION_SHARDS }}",
    "cargo xtask mutate-model-plan --shards \"$QUINT_MUTATION_SHARDS\" --github-output",
  ] {
    if !plan.contains(required) {
      return Err(format!("ci.yml job `qnt-mutants-plan` missing `{required}`"));
    }
  }
  let shards = extract_job_block(yaml, "qnt-mutants")?;
  for required in [
    "needs: [qnt-mutants-plan]",
    plan_if,
    "fail-fast: false",
    "matrix: ${{ fromJSON(needs.qnt-mutants-plan.outputs.matrix) }}",
    "SHARD_INDEX: ${{ matrix.shard }}",
    "SHARD_COUNT: ${{ needs.qnt-mutants-plan.outputs.shard-count }}",
    "cargo xtask mutate-model --shard \"$SHARD_INDEX/$SHARD_COUNT\"",
  ] {
    if !shards.contains(required) {
      return Err(format!("ci.yml job `qnt-mutants` missing `{required}`"));
    }
  }
  let gate = extract_job_block(yaml, "qnt-mutants-gate")?;
  for required in [
    "needs: [qnt-mutants-plan, qnt-mutants]",
    "if: ${{ !cancelled() && !inputs.lean-only && github.event_name != 'pull_request' && github.event_name != 'merge_group' && (github.workflow != 'CI' || github.event_name != 'workflow_dispatch' || inputs.jobs == 'all' || inputs.jobs == 'qnt-mutants') }}",
    "check-result: ${{ steps.gate.outcome }}",
    "PLAN_RESULT: ${{ needs.qnt-mutants-plan.result }}",
    "SHARD_COUNT: ${{ needs.qnt-mutants-plan.outputs.shard-count }}",
    "SHARDS_RESULT: ${{ needs.qnt-mutants.result }}",
    "cargo xtask mutate-model-gate \"$PLAN_RESULT\" \"$SHARD_COUNT\" \"$SHARDS_RESULT\"",
  ] {
    if !gate.contains(required) {
      return Err(format!("ci.yml job `qnt-mutants-gate` missing `{required}`"));
    }
  }
  Ok(())
}

#[test]
fn wave6_ci_and_main_pr_ci_guardrails_hold_and_negative_controls_fail() {
  let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root");
  let main_pr_ci = fs::read_to_string(root.join(".github/workflows/main-pr-ci.yml")).expect("read main-pr-ci.yml");
  let ci_yml = fs::read_to_string(root.join(".github/workflows/ci.yml")).expect("read ci.yml");

  check_main_pr_ci_guardrails(&main_pr_ci).expect("main-pr-ci.yml guardrails pass");
  check_ci_yml_guardrails(&ci_yml).expect("ci.yml guardrails pass");

  // Negative controls: breaking concurrency, cancel-in-progress, workflow == 'CI' guard, timeout, or inputs.jobs fails.
  let bad_main_cancel = main_pr_ci.replace(
    "github.event_name == 'pull_request' && github.event.action == 'synchronize'",
    "github.event.action == 'synchronize'",
  );
  assert!(check_main_pr_ci_guardrails(&bad_main_cancel).is_err(), "unrestricted cancel-in-progress must fail");

  let bad_main_mg = main_pr_ci.replace("github.event.merge_group.head_sha", "github.run_id");
  assert!(check_main_pr_ci_guardrails(&bad_main_mg).is_err(), "non-head_sha merge_group concurrency must fail");

  let bad_ci_workflow_guard =
    ci_yml.replace("github.workflow == 'CI' && github.event_name == 'push'", "github.event_name == 'push'");
  assert!(check_ci_yml_guardrails(&bad_ci_workflow_guard).is_err(), "dropping workflow == 'CI' guard must fail");

  for setting in ["timeout-minutes: 25", "QUINT_TIMEOUT_MINUTES: 25"] {
    let reverted = ci_yml.replace(setting, &setting.replace("25", "15"));
    assert!(check_ci_yml_guardrails(&reverted).is_err(), "reverting {setting} must fail");
  }
  let bad_ci_timeout = ci_yml.replace("timeout-minutes: 18", "timeout-minutes: 25");
  assert!(check_ci_yml_guardrails(&bad_ci_timeout).is_err(), "changing check timeout-minutes must fail");

  let bad_ci_dispatch = ci_yml.replace("inputs.jobs == 'veil'", "inputs.jobs == 'other'");
  assert!(check_ci_yml_guardrails(&bad_ci_dispatch).is_err(), "breaking inputs.jobs dispatch filter must fail");

  let bad_ci_cache = ci_yml.replace("prefix-key: \"v1-quint\"", "prefix-key: \"v1-check\"");
  assert!(check_ci_yml_guardrails(&bad_ci_cache).is_err(), "colliding rust-cache prefix-key must fail");

  let bad_apalache_cache = ci_yml.replacen(
    "key: apalache-${{ runner.os }}-${{ runner.arch }}-${{ steps.quint.outputs.version }}",
    "key: apalache-${{ runner.os }}-${{ hashFiles('mise.toml') }}",
    1,
  );
  assert!(check_ci_yml_guardrails(&bad_apalache_cache).is_err(), "hashFiles('mise.toml') apalache key must fail");

  let bad_quint_step_id = ci_yml.replacen("id: quint\n", "id: quint_renamed\n", 1);
  assert!(check_ci_yml_guardrails(&bad_quint_step_id).is_err(), "renaming id: quint in a job must fail");

  let bad_quint_version_out =
    ci_yml.replacen("printf 'version=%s\\n' \"$version\" >> \"$GITHUB_OUTPUT\"", "echo \"$version\"", 1);
  assert!(
    check_ci_yml_guardrails(&bad_quint_version_out).is_err(),
    "dropping version output in Resolve Quint version must fail"
  );

  let bad_apalache_save_key =
    ci_yml.replacen("key: ${{ steps.apalache_cache.outputs.cache-primary-key }}", "key: apalache-hardcoded", 1);
  assert!(
    check_ci_yml_guardrails(&bad_apalache_save_key).is_err(),
    "breaking apalache_cache save primary-key wiring must fail"
  );

  // Single-site negative control 1: removing pull_request exclusion ONLY from qnt-mutants-plan must fail.
  let bad_plan_pr_only = ci_yml.replacen(
    "github.event_name != 'pull_request' && github.event_name != 'merge_group'",
    "github.event_name != 'merge_group'",
    1,
  );
  assert!(
    check_ci_yml_guardrails(&bad_plan_pr_only).is_err(),
    "dropping pull_request exclusion only on qnt-mutants-plan must fail"
  );

  // Single-site negative control 2: miswiring SHARDS_RESULT in qnt-mutants-gate to plan result must fail.
  let bad_gate_env = ci_yml.replacen(
    "SHARDS_RESULT: ${{ needs.qnt-mutants.result }}",
    "SHARDS_RESULT: ${{ needs.qnt-mutants-plan.result }}",
    1,
  );
  assert!(
    check_ci_yml_guardrails(&bad_gate_env).is_err(),
    "miswiring SHARDS_RESULT to qnt-mutants-plan.result must fail"
  );

  let bad_mutants_gate = ci_yml.replace("cargo xtask mutate-model-gate", "true #");
  assert!(check_ci_yml_guardrails(&bad_mutants_gate).is_err(), "dropping anti-skip mutate-model-gate must fail");

  // Weekly workflow per-job dynamic sharding guardrails + single-site negative controls.
  let weekly_yml =
    fs::read_to_string(root.join(".github/workflows/verification-weekly.yml")).expect("read verification-weekly.yml");
  check_weekly_yml_guardrails(&weekly_yml).expect("verification-weekly.yml guardrails pass");

  // Single-site negative control 3: dropping schedule guard only from mutations-plan must fail.
  let bad_weekly_plan = weekly_yml.replacen(
    "if: ${{ needs.changes.outputs.run == 'true' && github.event_name == 'schedule' }}",
    "if: ${{ needs.changes.outputs.run == 'true' }}",
    1,
  );
  assert!(
    check_weekly_yml_guardrails(&bad_weekly_plan).is_err(),
    "dropping schedule guard only on mutations-plan must fail"
  );

  // Single-site negative control 4: dropping schedule guard only from mutations (second occurrence) must fail.
  let mut parts =
    weekly_yml.splitn(3, "if: ${{ needs.changes.outputs.run == 'true' && github.event_name == 'schedule' }}");
  let (p0, p1, p2) = (parts.next().unwrap(), parts.next().unwrap(), parts.next().unwrap());
  let bad_weekly_mutations = format!(
    "{p0}if: ${{{{ needs.changes.outputs.run == 'true' && github.event_name == 'schedule' }}}}{p1}if: ${{{{ needs.changes.outputs.run == 'true' }}}}{p2}"
  );
  assert!(
    check_weekly_yml_guardrails(&bad_weekly_mutations).is_err(),
    "dropping schedule guard only on mutations must fail"
  );

  // Single-site negative control 5: dropping failure check from weekly report if: must fail.
  let bad_weekly_report_failure = weekly_yml.replacen("contains(needs.*.result, 'failure') || ", "", 1);
  assert!(
    check_weekly_yml_guardrails(&bad_weekly_report_failure).is_err(),
    "dropping failure check from weekly report job must fail"
  );

  // Single-site negative control 6: breaking NEEDS_JSON wiring in weekly report must fail.
  let bad_weekly_report_needs_json = weekly_yml.replacen("NEEDS_JSON: ${{ toJSON(needs) }}", "NEEDS_JSON: \"{}\"", 1);
  assert!(
    check_weekly_yml_guardrails(&bad_weekly_report_needs_json).is_err(),
    "breaking NEEDS_JSON wiring in weekly report job must fail"
  );
}

fn collect_qnt_invariants(src: &str, root_invariant: &str) -> Result<Vec<String>, String> {
  let header = format!("val {root_invariant} = and {{");
  let mut lines = src.lines();
  let Some(_) = lines.find(|line| line.trim() == header) else {
    return Err(format!("missing root invariant `{header}`"));
  };
  let mut names = Vec::new();
  for line in lines {
    let trimmed = line.trim();
    if trimmed == "}" {
      return Ok(names);
    }
    let name = trimmed.trim_end_matches(',');
    if !name.is_empty() && !name.starts_with("//") {
      names.push(name.to_owned());
    }
  }
  Err(format!("unterminated root invariant `{header}`"))
}

const EXPECTED_WORKFLOW_INVARIANTS: [&str; 51] = [
  "queueNumberNeedsQueueRef",
  "queueCoversHistoryOnce",
  "queuePreservesOrderAndRef",
  "validQueueResolves",
  "statusSuccessOnlyOnSuccess",
  "sweepNeverCancelsLiveOrUnknownBranch",
  "sweepNeverCancelsOwnRunOrBranch",
  "sweepCancelsOnlyStaleMergeGroup",
  "sweepStaleMergeGroupCancels",
  "ignoredMissingReasonAlwaysRejected",
  "ignoredIssueRefRequiresOpen",
  "ignoredFreeFormRequiresAllowlist",
  "ignoredAuditPassesOnlyWhenClean",
  "dailyApiErrorFailsClosed",
  "dailyHealthyWithoutIssueIsNoOp",
  "dailyFailureAvoidsDuplicateIssue",
  "dailyRecoveryClosesExisting",
  "dailyUnrelatedIssueNeverManaged",
  "writtenBaseIntoMainIsVerifiedFirstParent",
  "verifiedTestMergeWritesItsFirstParent",
  "otherBranchWritesEventBase",
  "testMergeNeedsActualBaseThenHead",
  "testMergeNeedsEventBaseInFirstParentChain",
  "testMergeNeedsActualBaseOnMain",
  "matchingTestMergePasses",
  "groupHeadNeedsSameCommit",
  "groupFirstParentNeedsBaseInChain",
  "leanNoBaseRuns",
  "leanOtherEventsRun",
  "leanSkipNeedsNoRelevantChange",
  "leanUnchangedSkips",
  "mainPrCiMergeGroupNeverCancels",
  "mainPrCiCancelOnlyOnPrSynchronize",
  "ciWorkflowCallNeverInterferes",
  "ciPushMainNeverCancelsRunning",
  "ciPushMainReplacesPendingOnThirdPush",
  "synCheckSuppressionAlwaysFails",
  "synCheckPrAndMergeGroupRequireBase",
  "timeMarginExceedsOnlyAboveEightyPercent",
  "synCheckBasePullRequestRequiresCommit",
  "synCheckBaseMergeGroupRequiresCommit",
  "synCheckBasePushSkipsOnZeroBefore",
  "synCheckBaseDispatchSkipsOnEmpty",
  "veilNoBaseRuns",
  "veilOtherEventsRun",
  "veilSkipNeedsNoRelevantChange",
  "veilUnchangedSkips",
  "gatePassesOnlyWhenAllSucceed",
  "ciJobLeanOnlySkipsNonLean",
  "ciJobPrAndMergeGroupSkipQntMutants",
  "ciJobWorkflowCallUnaffectedByDispatchFilter",
];

fn check_split_partition(models: &[(&str, &str, &str)], expected: &[&str]) -> Result<(), String> {
  let mut seen = std::collections::BTreeMap::<String, &str>::new();
  for &(file, root_invariant, src) in models {
    let invariants = collect_qnt_invariants(src, root_invariant)?;
    if invariants.is_empty() {
      return Err(format!("{file}: root invariant `{root_invariant}` is empty"));
    }
    for name in invariants {
      let decl = format!("val {name} =");
      if !src.lines().any(|line| line.trim_start().starts_with(&decl)) {
        return Err(format!("{file}: missing declaration `{decl}`"));
      }
      if let Some(prev) = seen.insert(name.clone(), file) {
        return Err(format!("duplicate invariant `{name}` in `{prev}` and `{file}`"));
      }
    }
  }
  let actual: std::collections::BTreeSet<&str> = seen.keys().map(String::as_str).collect();
  let expected_set: std::collections::BTreeSet<&str> = expected.iter().copied().collect();
  if actual != expected_set {
    let missing: Vec<&str> = expected_set.difference(&actual).copied().collect();
    let unexpected: Vec<&str> = actual.difference(&expected_set).copied().collect();
    return Err(format!("invariant set mismatch: missing={missing:?}, unexpected={unexpected:?}"));
  }
  Ok(())
}

#[test]
fn workflow_split_models_partition_invariants_without_duplication() {
  let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("workspace root");
  let workflow_ops_qnt =
    fs::read_to_string(root.join("models/tooling/workflow_ops.qnt")).expect("read workflow_ops.qnt");
  let workflow_ci_qnt = fs::read_to_string(root.join("models/tooling/workflow_ci.qnt")).expect("read workflow_ci.qnt");
  let gate_veil_qnt =
    fs::read_to_string(root.join("models/tooling/workflow_gate_veil.qnt")).expect("read workflow_gate_veil.qnt");

  check_split_partition(
    &[
      ("models/tooling/workflow_ops.qnt", "workflowOpsInvariant", &workflow_ops_qnt),
      ("models/tooling/workflow_ci.qnt", "workflowCiInvariant", &workflow_ci_qnt),
      ("models/tooling/workflow_gate_veil.qnt", "workflowGateVeilInvariant", &gate_veil_qnt),
    ],
    &EXPECTED_WORKFLOW_INVARIANTS,
  )
  .expect("split workflow models must partition all expected invariants cleanly");

  // Negative control 1: duplicating an invariant across two split models must fail.
  let duplicated = format!("{workflow_ops_qnt}\n// duplicate test\n").replace(
    "    dailyUnrelatedIssueNeverManaged,\n  }",
    "    dailyUnrelatedIssueNeverManaged,\n    gatePassesOnlyWhenAllSucceed,\n  }\n  val gatePassesOnlyWhenAllSucceed = true",
  );
  assert!(
    check_split_partition(
      &[
        ("models/tooling/workflow_ops.qnt", "workflowOpsInvariant", &duplicated),
        ("models/tooling/workflow_ci.qnt", "workflowCiInvariant", &workflow_ci_qnt),
        ("models/tooling/workflow_gate_veil.qnt", "workflowGateVeilInvariant", &gate_veil_qnt),
      ],
      &EXPECTED_WORKFLOW_INVARIANTS,
    )
    .is_err(),
    "duplicate invariant across split models must fail partition check"
  );

  // Negative control 2: swapping one expected invariant for another declared predicate must fail.
  let swapped = workflow_ops_qnt.replace(
    "    dailyUnrelatedIssueNeverManaged,\n  }",
    "    swappedPlaceholderInvariant,\n  }\n  val swappedPlaceholderInvariant = true",
  );
  let swap_err = check_split_partition(
    &[
      ("models/tooling/workflow_ops.qnt", "workflowOpsInvariant", &swapped),
      ("models/tooling/workflow_ci.qnt", "workflowCiInvariant", &workflow_ci_qnt),
      ("models/tooling/workflow_gate_veil.qnt", "workflowGateVeilInvariant", &gate_veil_qnt),
    ],
    &EXPECTED_WORKFLOW_INVARIANTS,
  )
  .expect_err("swapping an invariant while preserving the count must fail exact set check");
  assert!(
    swap_err.contains("dailyUnrelatedIssueNeverManaged") && swap_err.contains("swappedPlaceholderInvariant"),
    "expected missing and unexpected invariant names in error, got: {swap_err}"
  );
}

/// The invariants that `mutate_model.qnt` held before the sharding decisions moved to `mutate_model_shard.qnt`.
const EXPECTED_MUTATE_MODEL_INVARIANTS: [&str; 13] = [
  "rejectedNeedsSameInvariants",
  "rejectedNeedsMbtMismatch",
  "matchingMutantIsRejected",
  "controlsAreNotRejected",
  "replacementHitsExactlyOnce",
  "otherEventsAlwaysRun",
  "noBaseRuns",
  "requiredChangeRuns",
  "relatedDefinitionsRun",
  "skipNeedsNoRelevantChange",
  "unchangedPullRequestSkips",
  "shardPartitionAndOrderValid",
  "shardGateAntiSkip",
];

#[test]
fn mutate_model_split_models_partition_invariants_without_duplication() {
  let read = |path: &str| fs::read_to_string(root().join(path)).unwrap_or_else(|error| panic!("read {path}: {error}"));
  let judge = read("models/tooling/mutate_model.qnt");
  let shard = read("models/tooling/mutate_model_shard.qnt");
  let check = |judge: &str, shard: &str| {
    check_split_partition(
      &[
        ("models/tooling/mutate_model.qnt", "mutateModelInvariant", judge),
        ("models/tooling/mutate_model_shard.qnt", "mutateModelShardInvariant", shard),
      ],
      &EXPECTED_MUTATE_MODEL_INVARIANTS,
    )
  };
  check(&judge, &shard).expect("split mutate_model models must partition all expected invariants cleanly");

  let tail = "    shardGateAntiSkip,\n  }";
  let duplicated = shard.replace(tail, "    shardGateAntiSkip,\n    noBaseRuns,\n  }\n  val noBaseRuns = true");
  let duplicate = check(&judge, &duplicated).expect_err("an invariant in both models must fail");
  assert!(duplicate.contains("duplicate invariant `noBaseRuns`"), "{duplicate}");

  let missing = check(&judge, &shard.replace(tail, "  }")).expect_err("a lost invariant must fail");
  assert!(missing.contains("missing=[\"shardGateAntiSkip\"]"), "{missing}");
}

/// The `run:` step of the job `check` in `ci.yml` named `name`, from its `- name:` line up to the next step.
fn check_step<'a>(yaml: &'a str, name: &str) -> &'a str {
  let start = yaml.find(&format!("      - name: {name}\n")).unwrap_or_else(|| panic!("ci.yml has no step {name}"));
  let rest = &yaml[start + 1..];
  let end = rest.find("\n      - ").map_or(rest.len(), |end| end + 1);
  &yaml[start..start + 1 + end]
}

/// Issue #173: on a pull request, the checks that diff against a base compare with the base that
/// `ci-checkout pull-request` verified and wrote, not with the base of the event, which can predate main.
#[test]
fn pull_request_checks_compare_with_the_base_that_ci_checkout_verified() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).expect("ci.yml");
  let checkout = check_step(&ci, "Verify pull request test merge parents");
  assert!(checkout.contains("id: pr_checkout\n"), "{checkout}");
  assert!(checkout.contains("if: ${{ github.event_name == 'pull_request' }}\n"), "{checkout}");
  assert!(checkout.contains("BASE_REF: ${{ github.base_ref }}\n"), "{checkout}");
  assert!(
    checkout.contains(r#"cargo xtask ci-checkout pull-request "$BASE_SHA" "$HEAD_SHA" "$BASE_REF""#),
    "{checkout}"
  );
  for name in ["Syn-check suppression and base guard", "Check formal verification evidence (pull_request)"] {
    let step = check_step(&ci, name);
    assert!(step.contains("PR_BASE: ${{ steps.pr_checkout.outputs.base }}\n"), "{name}: {step}");
    assert!(!step.contains("github.event.pull_request.base.sha"), "{name}: {step}");
  }
  // Only the steps of the job `check` see `steps.pr_checkout`; in another job the expression is empty.
  let check = &ci[ci.find("\n  check:\n").expect("job check")..ci.find("\n  quint:\n").expect("job quint")];
  assert_eq!(ci.matches("steps.pr_checkout.").count(), check.matches("steps.pr_checkout.").count());
}

const PR_RUNNER: &str = r#"    runs-on: >-
      ${{ vars.PR_RUNNER == 'self-hosted'
        && github.event_name == 'pull_request'
        && github.event.pull_request.head.repo.full_name == github.repository
        && fromJSON('["self-hosted", "linux", "X64", "fraktor-pr"]')
        || 'ubuntu-latest' }}"#;

const CI_WORKFLOW: &str = "/.github/workflows/ci.yml";

/// Reports whether a line has a `*` where YAML reads an alias. It errs on the side of reporting one.
fn has_alias(line: &str) -> bool {
  line.match_indices('*').any(|(at, _)| {
    let name = line[at + 1..].chars().next().is_some_and(|c| !c.is_whitespace());
    name && line[..at].trim_end().chars().next_back().is_none_or(|c| ":-,[{?".contains(c))
  })
}

/// Reads the permissions of a job or a workflow, whose key `permissions` is at `level` spaces.
/// Returns whether they are declared there, and fails on any permission outside the allowed ones.
fn read_only_permissions(lines: &[&str], level: usize) -> Result<bool, String> {
  let mut found = false;
  let mut mapping = None;
  for line in lines {
    let indent = line.len() - line.trim_start().len();
    let text = line.split_once(" #").map_or(*line, |(text, _)| text).trim();
    if mapping.is_some_and(|start| indent > start) {
      if !matches!(text, "contents: read" | "pull-requests: read") {
        return Err(format!("unexpected runner permission: {text}"));
      }
      continue;
    }
    mapping = None;
    if text.to_ascii_lowercase().contains("permissions") {
      match text {
        | "permissions:" => mapping = Some(indent),
        | "permissions: {}" => {},
        | _ => return Err(format!("unexpected permissions declaration: {text}")),
      }
      found |= indent == level;
    }
  }
  Ok(found)
}

fn check_runner_access(file: &str, yaml: &str, targets: &[&str]) -> Result<(), String> {
  if targets.is_empty() && !yaml.contains(CI_WORKFLOW) {
    return Ok(());
  }
  let lines: Vec<_> = yaml.lines().filter(|l| !l.trim().is_empty() && !l.trim_start().starts_with('#')).collect();
  let jobs = lines.iter().position(|line| *line == "jobs:");
  let jobs = jobs.ok_or_else(|| format!("{file}: no line is exactly `jobs:`, so the jobs cannot be checked"))?;
  let tail = &lines[jobs + 1..];
  let end = tail.iter().position(|line| !line.starts_with(' ')).unwrap_or(tail.len());
  let defaults = [&lines[..jobs], &tail[end..]].concat();
  let mut rest = &tail[..end];
  while let Some((header, body)) = rest.split_first() {
    let end = body.iter().position(|line| !line.starts_with("    ")).unwrap_or(body.len());
    let (job, next) = rest.split_at(end + 1);
    rest = next;
    let name = header.trim().trim_end_matches(':');
    if !targets.contains(&name) && !job.iter().any(|line| line.contains(CI_WORKFLOW)) {
      continue;
    }
    if defaults.iter().chain(job).any(|line| line.to_ascii_lowercase().contains("secrets")) {
      return Err(format!("{file}: {name}: the word `secrets` must not appear in a PR runner job; use github.token"));
    }
    if let Some(line) = defaults.iter().chain(job).find(|line| has_alias(line)) {
      return Err(format!("{file}: {name}: write the value out instead of a YAML alias: {line}"));
    }
    if !read_only_permissions(job, 4)? && !read_only_permissions(&defaults, 0)? {
      return Err(format!("{file}: {name}: missing read-only permissions"));
    }
  }
  Ok(())
}

fn check_runner_routing(file: &str, yaml: &str) -> Result<(), String> {
  let mut required = match file {
    | "ci.yml" => vec!["check", "aislop"],
    | "cargo-deny.yml" => vec!["deny"],
    | _ => Vec::new(),
  };
  check_runner_access(file, yaml, &required)?;
  let mut in_jobs = false;
  let mut job = "";
  let mut lines = yaml.lines().filter(|line| !line.trim().is_empty()).peekable();
  while let Some(line) = lines.next() {
    let trimmed = line.trim_start();
    if trimmed.starts_with('#') {
      continue;
    }
    if !line.starts_with(' ') {
      in_jobs = line == "jobs:";
      job = "";
    } else if in_jobs && line.starts_with("  ") && !line.starts_with("   ") {
      job = trimmed.strip_suffix(':').unwrap_or_default();
    }
    if line == "    runs-on: >-" && required.contains(&job) {
      for expected in PR_RUNNER.lines().skip(1) {
        if lines.next() != Some(expected) {
          return Err(format!("{file}: {job}: expected {expected}"));
        }
      }
      if lines.peek().is_some_and(|next| next.starts_with("      ")) {
        return Err(format!("{file}: {job}: unexpected runs-on continuation"));
      }
      required.retain(|name| *name != job);
    } else if line != "    runs-on: ubuntu-latest" && line.to_ascii_lowercase().contains("runs-on") {
      return Err(format!("{file}: {job}: unexpected runner: {line}"));
    }
  }
  if required.is_empty() {
    Ok(())
  } else {
    Err(format!("{file}: missing PR runner selection for {required:?}"))
  }
}

#[test]
fn runner_routing_only_allows_same_repository_pull_requests_on_three_jobs() {
  let mut files = Vec::new();
  for entry in fs::read_dir(root().join(".github/workflows")).expect("read workflows") {
    let path = entry.expect("entry").path();
    if path.extension().is_some_and(|ext| ext == "yml" || ext == "yaml") {
      let file = path.file_name().unwrap().to_str().unwrap().to_owned();
      let yaml = fs::read_to_string(&path).expect("read workflow");
      check_runner_routing(&file, &yaml).unwrap();
      files.push(file);
    }
  }
  for file in ["ci.yml", "cargo-deny.yml"] {
    assert!(files.iter().any(|name| name == file), "missing {file}");
  }
}

#[test]
fn runner_routing_rejects_merge_groups_forks_and_unlisted_jobs() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).unwrap();
  for invalid in [
    ci.replace(
      "vars.PR_RUNNER == 'self-hosted'",
      "github.event_name == 'merge_group' || vars.PR_RUNNER == 'self-hosted'",
    ),
    ci.replace("&& github.event.pull_request.head.repo.full_name == github.repository", ""),
    ci.replace("vars.PR_RUNNER == 'self-hosted'", "true"),
    ci.replace(PR_RUNNER, &format!("{PR_RUNNER}\n\n      extra")),
    ci.replacen("    runs-on: ubuntu-latest", PR_RUNNER, 1),
  ] {
    assert!(check_runner_routing("ci.yml", &invalid).is_err());
  }
  for runner in ["[self-hosted, linux]", "{labels: [self-hosted]}", "SELF-HOSTED", "*pr_runner"] {
    let extra = format!("jobs:\n  extra:\n    runs-on: {runner}");
    assert!(check_runner_routing("extra.yaml", &extra).is_err());
  }
}

#[test]
fn runner_routing_rejects_secrets_and_write_permissions() {
  let read = |file: &str| fs::read_to_string(root().join(".github/workflows").join(file)).unwrap();
  let ci = read("ci.yml");
  let deny = read("cargo-deny.yml");
  let caller = read("main-pr-ci.yml");
  for (file, invalid) in [
    ("ci.yml", ci.replace("  check:\n", "  check:\n    env: {KEY: \"${{ secrets.KEY }}\"}\n")),
    ("ci.yml", ci.replace("  aislop:\n", "  aislop:\n    env: {KEY: \"${{ secrets['KEY'] }}\"}\n")),
    ("ci.yml", ci.replace("  aislop:\n", "  aislop:\n    permissions: write-all\n")),
    ("ci.yml", ci.replace("  contents: read", "  contents: write")),
    ("ci.yml", ci.replace("  contents: read", "  contents: read\n  id-token: write")),
    ("cargo-deny.yml", deny.replace("contents: read", "contents: write")),
    ("main-pr-ci.yml", caller.replace("  ci:\n", "  ci:\n    secrets: inherit\n")),
    ("main-pr-ci.yml", caller.replace("  ci:\n", "  ci:\n    secrets:\n      TOKEN: ${{ github.token }}\n")),
    ("main-pr-ci.yml", caller.replace("pull-requests: read", "pull-requests: write")),
  ] {
    assert!(check_runner_routing(file, &invalid).is_err(), "{file} accepted unsafe access");
  }
  let token = ci.replace("  check:\n", "  check:\n    env: {GITHUB_TOKEN: \"${{ github.token }}\"}\n");
  check_runner_routing("ci.yml", &token).unwrap();
}

/// A YAML alias can bring in a secret that its anchor holds in another job.
#[test]
fn runner_access_rejects_aliases_in_the_jobs_on_the_pr_runners() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).unwrap();
  let anchored = ci.replace("  quint:\n", "  quint:\n    env: &keys {KEY: \"${{ secrets.KEY }}\"}\n");
  check_runner_routing("ci.yml", &anchored).unwrap();
  for alias in ["env: *keys", "env: {<<: *keys}", "env:\n      <<: *keys", "env:\n      *keys"] {
    let invalid = anchored.replace("  aislop:\n", &format!("  aislop:\n    {alias}\n"));
    assert!(check_runner_routing("ci.yml", &invalid).is_err(), "accepted {alias}");
  }
  let shell = ci.replace("  aislop:\n", "  aislop:\n    x-run: |\n      case $a in *) ls ./*.toml ;; esac\n");
  check_runner_routing("ci.yml", &shell).unwrap();
}

#[test]
fn runner_access_fails_when_the_jobs_key_is_not_found() {
  let caller = fs::read_to_string(root().join(".github/workflows/main-pr-ci.yml")).unwrap();
  let unread = caller.replace("\njobs:\n", "\njobs: # comment\n");
  assert_ne!(unread, caller);
  assert!(check_runner_routing("main-pr-ci.yml", &unread).is_err());
}

#[test]
fn runner_access_covers_every_spelling_of_a_call_to_ci() {
  let caller = fs::read_to_string(root().join(".github/workflows/main-pr-ci.yml")).unwrap();
  let local = "uses: ./.github/workflows/ci.yml";
  let remote = caller.replace(local, "uses: fraktor-io/fraktory/.github/workflows/ci.yml@main");
  check_runner_routing("main-pr-ci.yml", &remote).unwrap();
  let block = remote.replace("  ci:\n", "  ci:\n    secrets: inherit\n");
  let flow = format!("permissions:\n  contents: read\njobs:\n  ci: {{{local}, secrets: inherit}}\n");
  let writable = flow.replace("secrets: inherit", "permissions: write-all");
  for invalid in [block, flow, writable] {
    assert!(check_runner_routing("main-pr-ci.yml", &invalid).is_err(), "accepted {invalid}");
  }
}

#[test]
fn runner_access_reads_comments_and_the_permissions_that_apply_to_the_job() {
  let read = |file: &str| fs::read_to_string(root().join(".github/workflows").join(file)).unwrap();
  let ci = read("ci.yml").replace("  contents: read", "  contents: read # checkout");
  check_runner_routing("ci.yml", &ci).unwrap();
  let masked = ci.replace("contents: read # checkout", "contents: write # contents: read");
  assert!(check_runner_routing("ci.yml", &masked).is_err());

  // The permissions of a job replace the defaults of the workflow.
  let defaults = "\npermissions:\n  contents: read\n";
  let weekly = read("verification-weekly.yml").replace(defaults, &format!("{defaults}  issues: write\n"));
  assert!(weekly.contains("issues: write"));
  check_runner_routing("verification-weekly.yml", &weekly).unwrap();
  let input = "        with:\n          permissions: {}\n";
  let nested = read("ci.yml").replace("  contents: read", "  contents: write").replace("        with:\n", input);
  assert!(check_runner_routing("ci.yml", &nested).is_err());
}

/// The archive of a cache made on a GitHub runner unpacks outside `$HOME` on the PR runners.
#[test]
fn jobs_on_the_pr_runners_do_not_restore_caches() {
  let ci = fs::read_to_string(root().join(".github/workflows/ci.yml")).unwrap();
  let action = fs::read_to_string(root().join(".github/actions/quint-evaluator/action.yml")).unwrap();
  let job = |name: &str, next: &str| {
    let body = ci.split_once(&format!("\n  {name}:\n")).unwrap().1;
    body.split_once(&format!("\n  {next}:\n")).unwrap().0.to_owned()
  };
  let mut guarded = 0;
  for text in [job("check", "quint"), job("aislop", "lean"), action] {
    for step in text.split("\n    - ").flat_map(|part| part.split("\n      - ")) {
      let lines: Vec<_> = step.lines().map(str::trim).collect();
      let expected = if step.contains("uses: actions/cache/restore@") {
        "if: runner.environment != 'self-hosted'"
      } else if step.contains("uses: Swatinem/rust-cache@") {
        "lookup-only: ${{ runner.environment == 'self-hosted' }}"
      } else if step.contains("uses: jdx/mise-action@") {
        "cache: ${{ runner.environment != 'self-hosted' }}"
      } else {
        assert!(!step.contains("uses: actions/cache@"), "{step}");
        continue;
      };
      assert!(lines.contains(&expected), "expected {expected}: {step}");
      guarded += 1;
    }
  }
  assert_eq!(guarded, 4);
}

#[test]
fn evaluator_is_downloaded_without_a_restored_cache_and_always_verified() {
  let action = fs::read_to_string(root().join(".github/actions/quint-evaluator/action.yml")).unwrap();
  let download = action.split_once("- name: Download the Quint evaluator").unwrap().1;
  let (download, verify) = download.split_once("- name: Verify the Quint evaluator").unwrap();
  assert!(download.contains("if: steps.evaluator_cache.outputs.cache-hit != 'true'"));
  assert!(!download.contains("exit 0"));
  assert!(download.contains(r#""$ARCHIVE_SHA256" "$archive" | sha256sum --check"#));
  assert!(verify.contains(r#""$EXECUTABLE_SHA256" "$EVALUATOR_DIR/quint_evaluator" | sha256sum --check"#));
  assert!(verify.contains("if: github.ref == 'refs/heads/main' && steps.evaluator_cache.outputs.cache-hit != 'true'"));
}

fn check_trace_order_ci_wiring(ci_yml: &str) -> Result<(), String> {
  let check_job = ci_yml
    .split_once("\n  check:\n")
    .and_then(|(_, rest)| rest.split_once("\n  quint:\n"))
    .map(|(body, _)| body)
    .ok_or_else(|| "ci.yml に check ジョブが見つからない".to_owned())?;
  let ws_pos = check_job
    .find("- name: Workspace tests\n")
    .ok_or_else(|| "check ジョブに Workspace tests が見つからない".to_owned())?;
  let changed_pos = check_job
    .find("- name: Check mutant trace-order uniqueness (changed)\n")
    .ok_or_else(|| "check ジョブに Check mutant trace-order uniqueness (changed) が見つからない".to_owned())?;
  let all_pos = check_job
    .find("- name: Check mutant trace-order uniqueness (all)\n")
    .ok_or_else(|| "check ジョブに Check mutant trace-order uniqueness (all) が見つからない".to_owned())?;
  if !(ws_pos < changed_pos && changed_pos < all_pos) {
    return Err("check-mutant-trace-order のステップ順が Workspace tests 直後になっていない".to_owned());
  }
  if !check_job.contains("cargo xtask check-mutant-trace-order --changes \"$EVENT_NAME\" \"$BASE_SHA\"") {
    return Err("pull_request / merge_group 用の --changes 実行が欠落している".to_owned());
  }
  let changed_step = &check_job[changed_pos..all_pos];
  if !changed_step.contains("github.event.merge_group.base_sha") {
    return Err("merge_group 用の github.event.merge_group.base_sha 受け渡しが欠落している".to_owned());
  }
  if !changed_step.contains("github.event.pull_request.base.sha")
    || !changed_step.contains("steps.pr_checkout.outputs.base")
  {
    return Err("pull_request 用の base SHA 受け渡しが欠落している".to_owned());
  }
  if !check_job.contains("cargo xtask check-mutant-trace-order --all") {
    return Err("push: main 用の --all 実行が欠落している".to_owned());
  }
  let qnt_mutants_job = ci_yml.split_once("\n  qnt-mutants:\n").map(|(_, rest)| rest).unwrap_or("");
  if qnt_mutants_job.contains("check-mutant-trace-order") {
    return Err("check-mutant-trace-order を重い qnt-mutants ジョブへ組み込んではならない".to_owned());
  }
  Ok(())
}

#[test]
fn ci_wires_check_mutant_trace_order_in_rust_checks_and_not_qnt_mutants() {
  let ci_yml = fs::read_to_string(root().join(".github/workflows/ci.yml")).expect("read ci.yml");
  check_trace_order_ci_wiring(&ci_yml).expect("ci.yml must wire check-mutant-trace-order properly");

  let no_changes = ci_yml.replace("--changes \"$EVENT_NAME\" \"$BASE_SHA\"", "--all");
  assert!(check_trace_order_ci_wiring(&no_changes).is_err());

  let no_merge_group_base = ci_yml.replace("|| github.event.merge_group.base_sha }}", "|| '' }}");
  assert!(check_trace_order_ci_wiring(&no_merge_group_base).is_err());

  let no_all = ci_yml.replace("cargo xtask check-mutant-trace-order --all", "true");
  assert!(check_trace_order_ci_wiring(&no_all).is_err());

  let leaked_into_mutants = ci_yml
    .replace("name: Quint model mutations (shard", "name: Quint model mutations (shard # check-mutant-trace-order");
  assert!(check_trace_order_ci_wiring(&leaked_into_mutants).is_err());
}
