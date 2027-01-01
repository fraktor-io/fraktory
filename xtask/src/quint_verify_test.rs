use super::*;

fn os(items: &[&str]) -> Vec<OsString> {
  items.iter().map(OsString::from).collect()
}

#[test]
fn github_actions_runs_quint_verify_directly() {
  let args = os(&["--max-steps", "5", "m.qnt"]);
  let got = plan(&args, true, Some(PathBuf::from("/bin/timeout")), "300");
  assert_eq!(
    got,
    Invocation {
      program: OsString::from("quint"),
      args: os(&["verify", "--max-steps", "5", "m.qnt"]),
      used_timeout: false,
    }
  );
}

#[test]
fn local_run_is_bounded_by_timeout() {
  let args = os(&["--invariant", "inv", "m.qnt"]);
  let got = plan(&args, false, Some(PathBuf::from("/bin/timeout")), "300");
  assert_eq!(
    got,
    Invocation {
      program: OsString::from("/bin/timeout"),
      args: os(&["300", "quint", "verify", "--invariant", "inv", "m.qnt"]),
      used_timeout: true,
    }
  );
}

#[test]
fn local_run_without_timeout_runs_quint_directly() {
  let args = os(&["--inductive-invariant", "inv", "m.qnt"]);
  let got = plan(&args, false, None, "300");
  assert_eq!(
    got,
    Invocation {
      program: OsString::from("quint"),
      args: os(&["verify", "--inductive-invariant", "inv", "m.qnt"]),
      used_timeout: false,
    }
  );
}

#[test]
fn parse_requested_jobs_handles_defaults_bounds_and_invalid_values() {
  assert_eq!(parse_requested_jobs(None), Ok(0));
  assert_eq!(parse_requested_jobs(Some(OsStr::new(""))), Ok(0));
  assert_eq!(parse_requested_jobs(Some(OsStr::new("1"))), Ok(1));
  assert_eq!(parse_requested_jobs(Some(OsStr::new("3"))), Ok(3));
  assert_eq!(parse_requested_jobs(Some(OsStr::new("999"))), Ok(u8::MAX));

  for bad in ["0", "-1", "+2", "abc", " 2", "2 ", "1.5", "99999999999999999999999999999"] {
    assert!(parse_requested_jobs(Some(OsStr::new(bad))).is_err(), "expected error for {bad:?}");
  }
}

#[test]
fn jvm_args_appends_heap_limit_only_when_missing() {
  assert_eq!(jvm_args_with_heap_limit(None), "-Xmx2560m");
  assert_eq!(jvm_args_with_heap_limit(Some("")), "-Xmx2560m");
  assert_eq!(jvm_args_with_heap_limit(Some("  ")), "-Xmx2560m");
  assert_eq!(jvm_args_with_heap_limit(Some("-XX:+UseG1GC")), "-XX:+UseG1GC -Xmx2560m");
  assert_eq!(jvm_args_with_heap_limit(Some("-Xmx4096m")), "-Xmx4096m");
  assert_eq!(
    jvm_args_with_heap_limit(Some("-XX:+UseG1GC -XX:MaxRAMPercentage=50")),
    "-XX:+UseG1GC -XX:MaxRAMPercentage=50"
  );
}

#[test]
fn allocate_distinct_ports_returns_unique_nonzero_ports() {
  let ports = allocate_distinct_ports(8).expect("binds 8 ephemeral ports");
  assert_eq!(ports.len(), 8);
  assert!(ports.iter().all(|&p| p > 0));
  let unique: std::collections::HashSet<u16> = ports.iter().copied().collect();
  assert_eq!(unique.len(), 8);
}

#[test]
fn has_cached_apalache_prefers_quint_home_and_requires_executable_file() {
  let base = env::temp_dir().join(format!("xtask-quint-home-test-{}", std::process::id()));
  let _ = fs::remove_dir_all(&base);
  let qh = base.join("custom-quint-home");
  let home = base.join("home");
  let bin = qh.join("apalache-dist-0.62.4/apalache/bin/apalache-mc");
  fs::create_dir_all(bin.parent().expect("parent")).expect("create bin parent");
  fs::create_dir_all(&home).expect("create home");
  fs::write(&bin, "#!/bin/sh\n").expect("write bin");
  #[cfg(unix)]
  // `has_cached_apalache` only reads the mode of this file, and nothing runs it.
  #[allow(clippy::disallowed_methods)]
  fs::set_permissions(&bin, fs::Permissions::from_mode(0o644)).expect("set non-exec");
  #[cfg(unix)]
  assert!(!has_cached_apalache(Some(qh.as_os_str()), Some(home.as_os_str())));
  #[cfg(unix)]
  // `has_cached_apalache` only reads the mode of this file, and nothing runs it.
  #[allow(clippy::disallowed_methods)]
  fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).expect("set exec");
  assert!(has_cached_apalache(Some(qh.as_os_str()), Some(home.as_os_str())));
  assert!(!has_cached_apalache(None, Some(home.as_os_str())));
  let _ = fs::remove_dir_all(&base);
}
