#[cfg(unix)]
use std::{ffi::OsStr, os::unix::ffi::OsStrExt};

#[cfg(unix)]
use super::shard::is_mutants_json_file_name;

#[cfg(unix)]
#[test]
fn non_utf8_mutants_filename_is_detected_by_bytes() {
  let candidate = OsStr::from_bytes(b"\xffbad.mutants.json");
  assert!(matches!(is_mutants_json_file_name(candidate), Ok(true)));
  let non_candidate = OsStr::from_bytes(b"\xffbad.qnt");
  assert!(matches!(is_mutants_json_file_name(non_candidate), Ok(false)));
}
