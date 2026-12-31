use super::{utc_date, workflow_file};

#[test]
fn the_date_is_the_utc_calendar_date() {
  for (seconds, date) in [
    (0, "1970-01-01"),
    (-1, "1969-12-31"),
    (951_782_400, "2000-02-29"),
    (1_709_164_800, "2024-02-29"),
    (1_798_675_199, "2026-12-30"),
    (1_798_675_200, "2026-12-31"),
    (4_102_444_800, "2100-01-01"),
    (253_402_300_799, "9999-12-31"),
  ] {
    assert_eq!(utc_date(seconds), date, "{seconds}");
  }
}

#[test]
fn the_workflow_file_is_the_basename_before_the_last_at() {
  assert_eq!(workflow_file("o/r/.github/workflows/verification-weekly.yml@refs/heads/main"), "verification-weekly.yml");
  assert_eq!(workflow_file("o/r/.github/workflows/a@b.yml@refs/heads/x@y"), "x");
  assert_eq!(workflow_file("weekly.yml"), "weekly.yml");
  assert_eq!(workflow_file("a/b/"), "b");
  assert_eq!(workflow_file("///"), "/");
  assert_eq!(workflow_file(""), "");
}
