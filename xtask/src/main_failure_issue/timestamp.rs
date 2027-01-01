//! RFC 3339 timestamps, normalized to UTC so that equal instants compare as equal.

use std::fmt;

use crate::{
  merge_group_sweep::days_from_civil,
  weekly::{now, utc_date},
};

const DAY: i64 = 86_400;

/// The seconds of 0000-01-01T00:00:00Z and of the first instant after the year 9999, which four digits cannot write.
const YEARS: std::ops::Range<i64> = -62_167_219_200..253_402_300_800;

/// An instant. The order of the fields makes the derived order the order in time.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Timestamp {
  seconds: i64,
  nanos: u32,
}

impl Timestamp {
  /// The current time, in whole seconds as GitHub reports it.
  pub(super) fn now() -> Result<Self, String> {
    Ok(Self { seconds: now()?, nanos: 0 })
  }

  /// Reads `YYYY-MM-DDTHH:MM:SS(.frac)?(Z|[+-]HH:MM)`.
  ///
  /// Rejects a fraction finer than a nanosecond, which could not be compared exactly, and a leap second.
  pub(super) fn parse(text: &str) -> Option<Self> {
    let (local, rest) = text.split_at_checked(19)?;
    if [4, 7, 10, 13, 16].map(|at| local.as_bytes()[at]) != *b"--T::" {
      return None;
    }
    let field = |start, length, range| number(local.get(start..start + length)?, length, range);
    let (year, month, day) = (field(0, 4, 0..=9999)?, field(5, 2, 1..=12)?, field(8, 2, 1..=31)?);
    let midnight = days_from_civil(year, u32::try_from(month).ok()?, u32::try_from(day).ok()?)? * DAY;
    // A day that the month lacks becomes a day of the next month.
    if utc_date(midnight) != local.get(..10)? {
      return None;
    }
    let clock = field(11, 2, 0..=23)? * 3_600 + field(14, 2, 0..=59)? * 60 + field(17, 2, 0..=59)?;
    let (nanos, zone) = split_fraction(rest)?;
    let seconds = midnight + clock - offset(zone)?;
    YEARS.contains(&seconds).then_some(Self { seconds, nanos })
  }
}

impl fmt::Display for Timestamp {
  fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    let clock = self.seconds.rem_euclid(DAY);
    write!(f, "{}T{:02}:{:02}:{:02}", utc_date(self.seconds), clock / 3_600, clock / 60 % 60, clock % 60)?;
    if self.nanos > 0 {
      write!(f, ".{:09}", self.nanos)?;
    }
    f.write_str("Z")
  }
}

fn number(text: &str, length: usize, range: std::ops::RangeInclusive<i64>) -> Option<i64> {
  let is_digits = text.len() == length && text.bytes().all(|byte| byte.is_ascii_digit());
  text.parse().ok().filter(|value| is_digits && range.contains(value))
}

/// The nanoseconds of an optional fraction, and the time zone after it.
fn split_fraction(text: &str) -> Option<(u32, &str)> {
  let Some(fraction) = text.strip_prefix('.') else {
    return Some((0, text));
  };
  let (digits, zone) = fraction.split_at(fraction.bytes().take_while(u8::is_ascii_digit).count());
  let nanos = format!("{digits:0<9}").parse().ok().filter(|_| (1..=9).contains(&digits.len()))?;
  Some((nanos, zone))
}

/// How many seconds the time zone is ahead of UTC.
fn offset(zone: &str) -> Option<i64> {
  if zone == "Z" {
    return Some(0);
  }
  let (sign, clock) = zone.split_at_checked(1)?;
  let (hour, minute) = clock.split_once(':')?;
  let seconds = number(hour, 2, 0..=23)? * 3_600 + number(minute, 2, 0..=59)? * 60;
  match sign {
    | "+" => Some(seconds),
    | "-" => Some(-seconds),
    | _ => None,
  }
}

#[cfg(test)]
#[path = "timestamp_test.rs"]
mod tests;
