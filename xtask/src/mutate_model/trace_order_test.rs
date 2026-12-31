use std::{
  env,
  ffi::OsStr,
  fs,
  path::PathBuf,
  process::Command,
  thread,
  time::{Duration, Instant},
};

use super::harness::{
  resolve_quint_in_path, run_tool_with_timeout, verify_process_and_summary, verify_replay_health, ReplayHealth,
  TimedRan,
};
use super::shim::parse_quint_run_args;

fn clean_ran(code: Option<i32>, stdout: &str, stderr: &str) -> TimedRan {
  TimedRan {
    code,
    signal: None,
    timed_out: false,
    stdout: stdout.to_owned(),
    stderr: stderr.to_owned(),
    output_truncated: false,
    io_error: None,
  }
}

#[test]
fn parse_quint_run_args_requires_both_flags() {
  let ok = parse_quint_run_args(&[
    "run".into(),
    "--mbt".into(),
    "--out-itf".into(),
    "/tmp/trace_{seq}.itf.json".into(),
    "--n-traces".into(),
    "32".into(),
  ]);
  assert_eq!(ok, Ok(("/tmp/trace_{seq}.itf.json".to_owned(), 32)));

  assert!(parse_quint_run_args(&["run".into(), "--n-traces".into(), "32".into()]).is_err());
  assert!(parse_quint_run_args(&["run".into(), "--out-itf=/tmp/a.itf.json".into()]).is_err());
  assert!(parse_quint_run_args(&["--out-itf=/tmp/a.itf.json".into(), "--n-traces=0".into()]).is_err());
}

#[test]
fn verify_replay_health_rejects_unhealthy_runs_even_with_divergence_output() {
  let fake_divergence = "Action taken: decide\nSpecification and implementation states diverge\n";
  let valid_fail_summary =
    "test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n";
  let clean_stdout = format!("{fake_divergence}{valid_fail_summary}");

  let mut signalled = clean_ran(None, &clean_stdout, "");
  signalled.signal = Some(9);
  assert!(matches!(verify_replay_health(&signalled, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let mut timed_out = clean_ran(Some(101), &clean_stdout, "");
  timed_out.timed_out = true;
  assert!(matches!(verify_replay_health(&timed_out, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let clean_fail = clean_ran(Some(101), &clean_stdout, "");
  assert!(matches!(verify_replay_health(&clean_fail, None), ReplayHealth::Unhealthy(_)));
  assert!(matches!(verify_replay_health(&clean_fail, Some("replay:1\nreplay:1\n")), ReplayHealth::Unhealthy(_)));

  let bad_exit = clean_ran(Some(2), &clean_stdout, "");
  assert!(matches!(verify_replay_health(&bad_exit, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let two_failed = clean_ran(
    Some(101),
    &format!("{fake_divergence}test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out;\n"),
    "",
  );
  assert!(matches!(verify_replay_health(&two_failed, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let duplicate_summary = clean_ran(
    Some(101),
    &format!(
      "{fake_divergence}{valid_fail_summary}test result: FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out;\n"
    ),
    "",
  );
  assert!(matches!(verify_replay_health(&duplicate_summary, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let stderr_only_summary = clean_ran(Some(101), fake_divergence, valid_fail_summary);
  assert!(matches!(verify_replay_health(&stderr_only_summary, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let nonzero_ignored = clean_ran(
    Some(101),
    &format!("{fake_divergence}test result: FAILED. 0 passed; 1 failed; 1 ignored; 0 measured; 0 filtered out;\n"),
    "",
  );
  assert!(matches!(verify_replay_health(&nonzero_ignored, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let mut truncated = clean_ran(Some(101), &clean_stdout, "");
  truncated.output_truncated = true;
  assert!(matches!(verify_replay_health(&truncated, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let mut io_failed = clean_ran(Some(101), &clean_stdout, "");
  io_failed.io_error = Some("broken pipe".to_owned());
  assert!(matches!(verify_replay_health(&io_failed, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let extra_field_same_line = clean_ran(
    Some(101),
    &format!(
      "{fake_divergence}test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; 2 failed; finished in 0.01s\n"
    ),
    "",
  );
  assert!(matches!(verify_replay_health(&extra_field_same_line, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let extra_tail_token = clean_ran(
    Some(101),
    &format!(
      "{fake_divergence}test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; 2 failed\n"
    ),
    "",
  );
  assert!(matches!(verify_replay_health(&extra_tail_token, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let duplicate_no_space = clean_ran(
    Some(101),
    &format!(
      "{fake_divergence}{valid_fail_summary}test result:FAILED. 0 passed; 2 failed; 0 ignored; 0 measured; 0 filtered out;\n"
    ),
    "",
  );
  assert!(matches!(verify_replay_health(&duplicate_no_space, Some("replay:1\n")), ReplayHealth::Unhealthy(_)));

  let valid_without_timing = clean_ran(
    Some(101),
    &format!("{fake_divergence}test result: FAILED. 0 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out;\n"),
    "",
  );
  assert_eq!(verify_replay_health(&valid_without_timing, Some("replay:1\n")), ReplayHealth::FailedCleanly);

  let valid_ok_with_timing = clean_ran(
    Some(0),
    "test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s\n",
    "",
  );
  assert_eq!(verify_replay_health(&valid_ok_with_timing, Some("replay:1\n")), ReplayHealth::Passed);

  assert_eq!(verify_replay_health(&clean_fail, Some("replay:1\n")), ReplayHealth::FailedCleanly);
  assert_eq!(verify_process_and_summary(&clean_fail), ReplayHealth::FailedCleanly);
}

#[cfg(unix)]
fn process_is_alive(pid: &str) -> bool {
  Command::new("kill")
    .args(["-0", pid])
    .stdout(std::process::Stdio::null())
    .stderr(std::process::Stdio::null())
    .status()
    .is_ok_and(|status| status.success())
}

#[cfg(unix)]
fn wait_until_dead(pid: &str, max_wait: Duration) -> bool {
  let deadline = Instant::now() + max_wait;
  while Instant::now() < deadline {
    if !process_is_alive(pid) {
      return true;
    }
    thread::sleep(Duration::from_millis(20));
  }
  !process_is_alive(pid)
}

#[cfg(unix)]
fn temp_pid_file(tag: &str) -> PathBuf {
  env::temp_dir().join(format!("fraktory-trace-order-{tag}-{}.pid", std::process::id()))
}

#[test]
#[cfg(unix)]
fn timeout_terminates_process_group_without_hanging_on_descendant_pipes() {
  let pid_file = temp_pid_file("timeout");
  let _ = fs::remove_file(&pid_file);
  let started = Instant::now();
  let mut cmd = Command::new("sh");
  cmd.args(["-c", r#"sleep 30 & printf '%s\n' "$!" > "$1"; wait"#, "_", &pid_file.to_string_lossy()]);
  let Ok(ran) = run_tool_with_timeout(&mut cmd, Duration::from_secs(2)) else {
    panic!("run_tool_with_timeout failed");
  };
  let elapsed = started.elapsed();
  let desc_pid = fs::read_to_string(&pid_file).unwrap_or_default().trim().to_owned();
  let _ = fs::remove_file(&pid_file);

  assert!(ran.timed_out, "expected timeout");
  assert!(ran.io_error.is_none(), "expected pipe EOF after group kill, got {:?}", ran.io_error);
  assert!(!desc_pid.is_empty(), "descendant pid should have been recorded");
  assert!(wait_until_dead(&desc_pid, Duration::from_secs(1)), "descendant {desc_pid} survived timeout kill");
  assert!(elapsed < Duration::from_secs(10), "hung waiting on descendant pipe: {elapsed:?}");
  assert!(matches!(verify_process_and_summary(&ran), ReplayHealth::Unhealthy(_)));
}

#[test]
#[cfg(unix)]
fn parent_exit_with_descendant_holding_pipe_kills_group_and_rejects() {
  let pid_file = temp_pid_file("orphan");
  let _ = fs::remove_file(&pid_file);
  let started = Instant::now();
  let mut cmd = Command::new("sh");
  cmd.args([
    "-c",
    r#"echo 'test result: ok. 1 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s'; sleep 30 & printf '%s\n' "$!" > "$1"; exit 0"#,
    "_",
    &pid_file.to_string_lossy(),
  ]);
  let Ok(ran) = run_tool_with_timeout(&mut cmd, Duration::from_secs(5)) else {
    panic!("run_tool_with_timeout failed");
  };
  let elapsed = started.elapsed();
  let desc_pid = fs::read_to_string(&pid_file).unwrap_or_default().trim().to_owned();
  let _ = fs::remove_file(&pid_file);

  assert!(!ran.timed_out, "parent exited before timeout");
  assert_eq!(ran.code, Some(0));
  assert!(ran.io_error.is_some(), "expected descendant pipe retention to be flagged as io_error");
  assert!(!desc_pid.is_empty(), "descendant pid should have been recorded");
  assert!(wait_until_dead(&desc_pid, Duration::from_secs(1)), "descendant {desc_pid} survived cleanup kill");
  assert!(elapsed < Duration::from_secs(5), "hung waiting on orphaned descendant pipe: {elapsed:?}");
  assert!(matches!(verify_process_and_summary(&ran), ReplayHealth::Unhealthy(_)));
}

#[test]
#[cfg(unix)]
fn resolve_quint_in_path_absolutizes_relative_entry_preserving_symlink() {
  use std::os::unix::fs::{symlink, PermissionsExt};

  let root = env::temp_dir().join(format!("fraktory-trace-order-relpath-{}", std::process::id()));
  let _ = fs::remove_dir_all(&root);
  let real_dir = root.join("real");
  let rel_bin = root.join("rel_bin");
  let other_dir = root.join("other");
  fs::create_dir_all(&real_dir).expect("create real_dir");
  fs::create_dir_all(&rel_bin).expect("create rel_bin");
  fs::create_dir_all(&other_dir).expect("create other_dir");

  let target = real_dir.join("actual_tool");
  fs::write(&target, "#!/bin/sh\nprintf '%s\\n' \"$0\"\n").expect("write target");
  let mut perms = fs::metadata(&target).expect("metadata").permissions();
  perms.set_mode(0o755);
  fs::set_permissions(&target, perms).expect("chmod target");

  let link_path = rel_bin.join("quint");
  symlink("../real/actual_tool", &link_path).expect("create symlink");

  let Ok(resolved) = resolve_quint_in_path(OsStr::new("rel_bin"), &root) else {
    let _ = fs::remove_dir_all(&root);
    panic!("resolve relative PATH failed");
  };
  assert!(resolved.is_absolute(), "resolved path must be absolute: {}", resolved.display());
  assert_eq!(resolved, link_path, "symlink path must not be canonicalized");
  assert_eq!(resolved.file_name(), Some(OsStr::new("quint")));
  assert!(fs::symlink_metadata(&resolved).expect("symlink_metadata").file_type().is_symlink());

  let output = Command::new(&resolved).current_dir(&other_dir).output().expect("exec from another cwd");
  let _ = fs::remove_dir_all(&root);

  assert!(output.status.success(), "expected resolved symlink to execute from other_dir");
  let stdout = String::from_utf8_lossy(&output.stdout);
  assert_eq!(stdout.trim(), link_path.to_string_lossy());
}
