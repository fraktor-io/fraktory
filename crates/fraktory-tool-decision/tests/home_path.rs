//! Unit and property-based tests for `fraktory_tool_decision::home_path`.
//!
//! `cargo xtask check-local-paths` reads this file too, so a rejected path is always joined at run time.

use fraktory_tool_decision::home_path::{exposes_home, is_allowed_name};
use proptest::{collection, prelude::*, sample::select};

const ALLOWED: [&str; 6] = ["<user>", "user", "username", "example", "runner", "runneradmin"];
const MACOS: &str = "/Users/";
const LINUX: &str = "/home/";
const WINDOWS: [&str; 7] =
  ["C:\\Users\\", "d:\\users\\", "C:/Users/", "z:/users/", "C:\\\\Users\\\\", "C:\\USERS\\", "C:/USERS/"];

fn homes() -> Vec<&'static str> {
  [MACOS, LINUX].into_iter().chain(WINDOWS).collect()
}

fn exposes(parts: &[&str]) -> bool {
  exposes_home(parts.concat().as_bytes())
}

fn is_separator(byte: u8) -> bool {
  matches!(byte, b'/' | b'\\')
}

fn ends_name(byte: u8) -> bool {
  byte <= b' ' || b"/\\()[]{}<>\"'`,;:|\x7f".contains(&byte)
}

/// `line` after one or more separators.
fn after_separators(line: &[u8]) -> Option<&[u8]> {
  let count = line.iter().take_while(|&&byte| is_separator(byte)).count();
  (count > 0).then(|| &line[count..])
}

fn after_any<'a>(line: &'a [u8], words: &[&str]) -> Option<&'a [u8]> {
  words.iter().find_map(|word| line.strip_prefix(word.as_bytes())).and_then(after_separators)
}

fn reference_user(before: Option<u8>, rest: &[u8]) -> Option<&[u8]> {
  if rest[0] == b'/' {
    let joined = before.is_some_and(|byte| byte.is_ascii_alphanumeric() || b"_-.".contains(&byte));
    return if joined { None } else { after_any(&rest[1..], &["Users", "home"]) };
  }
  if !rest[0].is_ascii_alphabetic() || before.is_some_and(|byte| byte.is_ascii_alphanumeric()) {
    return None;
  }
  after_any(after_separators(rest[1..].strip_prefix(b":")?)?, &["Users", "users", "USERS"])
}

fn reference_is_private(name: &[u8]) -> bool {
  let allowed = ALLOWED.iter().any(|word| {
    name.strip_prefix(word.as_bytes()).is_some_and(|rest| rest.first().is_none_or(|&byte| ends_name(byte)))
  });
  name.first().is_some_and(|&byte| byte == b'<' || !ends_name(byte)) && !allowed
}

/// The rule on slices, written without the indices of the decision.
fn reference(line: &[u8]) -> bool {
  (0..line.len()).any(|i| {
    let before = i.checked_sub(1).map(|j| line[j]);
    reference_user(before, &line[i..]).is_some_and(reference_is_private)
  })
}

#[test]
fn a_private_home_is_found_on_every_os() {
  for home in homes() {
    for name in ["somebody", "some.body", "some-body_1", "利用者", "<somebody>", "Runner"] {
      assert!(exposes(&[home, name]), "{home} {name}");
      assert!(exposes(&["path = \"", home, name, "/src\""]), "{home} {name}");
    }
  }
}

#[test]
fn allowed_names_pass_on_every_os() {
  for home in homes() {
    for name in ALLOWED {
      assert!(!exposes(&[home, name]), "{home} {name}");
      assert!(!exposes(&["`", home, name, "/src`"]), "{home} {name}");
    }
  }
}

#[test]
fn a_home_without_a_name_passes() {
  for home in homes() {
    assert!(!exposes(&[home]), "{home}");
    assert!(!exposes(&["\"", home, "\""]), "{home}");
  }
}

#[test]
fn only_a_path_at_a_boundary_counts() {
  assert!(!exposes(&["https://example.com", LINUX, "somebody"]));
  assert!(!exposes(&["src", MACOS, "somebody"]));
  assert!(!exposes(&["abC:\\Users\\", "somebody"]));
  assert!(!exposes(&["/homes/", "somebody"]));
  assert!(exposes(&["file://", MACOS, "somebody"]));
  assert!(exposes(&["PATH=", LINUX, "somebody"]));
  assert!(exposes(&["パス", LINUX, "somebody"]));
}

#[test]
fn an_allowed_name_does_not_hide_a_private_one() {
  for home in homes() {
    assert!(exposes(&[home, "runner/bin:", home, "somebody/bin"]), "{home}");
  }
}

/// Bytes that often form a home directory, so that random lines reach every branch.
fn piece() -> impl Strategy<Value = Vec<u8>> {
  let words =
    ["/", "\\", "Users", "users", "USERS", "home", "C:", ":", "<", ">", "user", "runner", "admin", "x", " ", "."];
  prop_oneof![8 => select(words.to_vec()).prop_map(|word| word.as_bytes().to_vec()), 1 => any::<u8>().prop_map(|b| vec![b])]
}

fn line() -> impl Strategy<Value = Vec<u8>> {
  collection::vec(piece(), 0..14).prop_map(|pieces| pieces.concat())
}

proptest! {
  #![proptest_config(ProptestConfig::with_cases(2048))]

  #[test]
  fn the_decision_matches_the_reference_rule(line in line()) {
    prop_assert_eq!(exposes_home(&line), reference(&line));
  }

  #[test]
  fn every_private_name_is_found_on_every_os(
    home in select(homes()),
    name in "[A-Za-z0-9._あ-ん-]{1,24}",
    before in "([ -~]{0,20}[ \"'(=:])?",
    after in "([/\\\\ \"'):][ -~]{0,20})?",
  ) {
    prop_assume!(!ALLOWED.contains(&name.as_str()));
    prop_assert!(exposes(&[&before, home, &name, &after]));
  }

  #[test]
  fn lines_with_only_allowed_names_pass(
    paths in prop::collection::vec((select(homes()), select(ALLOWED.to_vec())), 0..5),
  ) {
    let line: String = paths.iter().map(|(home, name)| [" ", home, name, "/x"].concat()).collect();
    prop_assert!(!exposes_home(line.as_bytes()));
  }

  #[test]
  fn a_longer_name_is_not_allowed(name in select(ALLOWED.to_vec()), more in "[A-Za-z0-9._-]{1,8}") {
    let longer = [name, more.as_str()].concat();
    prop_assume!(!ALLOWED.contains(&longer.as_str()));
    prop_assert!(is_allowed_name(name.as_bytes(), 0));
    prop_assert!(!is_allowed_name(longer.as_bytes(), 0));
  }

  #[test]
  fn any_bytes_return(line in prop::collection::vec(any::<u8>(), 0..200), start in any::<usize>()) {
    let _ = exposes_home(&line);
    let _ = is_allowed_name(&line, start);
  }
}
