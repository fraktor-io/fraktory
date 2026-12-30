//! Byte-level rules for home directories, written with indexed `while` loops for Aeneas.

const fn is_letter(byte: u8) -> bool {
  (byte >= b'A' && byte <= b'Z') || (byte >= b'a' && byte <= b'z')
}

const fn is_alphanumeric(byte: u8) -> bool {
  is_letter(byte) || (byte >= b'0' && byte <= b'9')
}

/// Whether `byte` before `/` makes the path a continuation of another one, such as `example.com/home/`.
const fn is_path_word(byte: u8) -> bool {
  is_alphanumeric(byte) || byte == b'_' || byte == b'-' || byte == b'.'
}

const fn is_separator(byte: u8) -> bool {
  byte == b'/' || byte == b'\\'
}

const fn is_bracket(byte: u8) -> bool {
  byte == b'('
    || byte == b')'
    || byte == b'['
    || byte == b']'
    || byte == b'{'
    || byte == b'}'
    || byte == b'<'
    || byte == b'>'
}

const fn is_punctuation(byte: u8) -> bool {
  byte == b'"'
    || byte == b'\''
    || byte == b'`'
    || byte == b','
    || byte == b';'
    || byte == b':'
    || byte == b'|'
    || byte == 0x7F
}

/// Whether `byte` cannot be a part of a user name. Every other byte, non-ASCII ones included, continues the name.
const fn ends_name(byte: u8) -> bool {
  byte <= b' ' || is_separator(byte) || is_bracket(byte) || is_punctuation(byte)
}

/// Whether `word` is in `line` at `start`.
const fn word_at(line: &[u8], start: usize, word: &[u8]) -> bool {
  if start > line.len() || line.len() - start < word.len() {
    return false;
  }
  let mut i = 0;
  while i < word.len() {
    if line[start + i] != word[i] {
      return false;
    }
    i += 1;
  }
  true
}

/// The end of the separators at `start`. String literals double a separator, so a run counts as one.
const fn separators_end(line: &[u8], start: usize) -> usize {
  let mut i = start;
  while i < line.len() {
    if !is_separator(line[i]) {
      return i;
    }
    i += 1;
  }
  i
}

/// The start of the path segment after the separators at `at`, or `None` when no separator is there.
const fn next_segment(line: &[u8], at: usize) -> Option<usize> {
  let end = separators_end(line, at);
  if end == at {
    None
  } else {
    Some(end)
  }
}

const fn continues_path(line: &[u8], i: usize) -> bool {
  i > 0 && is_path_word(line[i - 1])
}

const fn continues_word(line: &[u8], i: usize) -> bool {
  i > 0 && is_alphanumeric(line[i - 1])
}

/// The start of the user name when `/Users/` (macOS) or `/home/` (Linux) starts at `i`.
const fn unix_user(line: &[u8], i: usize) -> Option<usize> {
  if line[i] != b'/' || continues_path(line, i) {
    return None;
  }
  if word_at(line, i + 1, b"Users") {
    return next_segment(line, i + 6);
  }
  if word_at(line, i + 1, b"home") {
    return next_segment(line, i + 5);
  }
  None
}

const fn is_windows_users(line: &[u8], at: usize) -> bool {
  word_at(line, at, b"Users") || word_at(line, at, b"users") || word_at(line, at, b"USERS")
}

/// The start of the user name when `<drive>:\Users\` or `<drive>:/Users/` starts at `i`.
const fn windows_user(line: &[u8], i: usize) -> Option<usize> {
  if !is_letter(line[i]) || continues_word(line, i) {
    return None;
  }
  if !word_at(line, i + 1, b":") {
    return None;
  }
  let Some(users) = next_segment(line, i + 2) else {
    return None;
  };
  if !is_windows_users(line, users) {
    return None;
  }
  next_segment(line, users + 5)
}

/// Whether the name at `start` is exactly `name`.
const fn is_name(line: &[u8], start: usize, name: &[u8]) -> bool {
  if !word_at(line, start, name) {
    return false;
  }
  let end = start + name.len();
  end >= line.len() || ends_name(line[end])
}

/// Whether the user name that starts at `start` is a placeholder or a fixed user of a CI runner.
#[must_use]
pub const fn is_allowed_name(line: &[u8], start: usize) -> bool {
  is_name(line, start, b"<user>")
    || is_name(line, start, b"user")
    || is_name(line, start, b"username")
    || is_name(line, start, b"example")
    || is_name(line, start, b"runner")
    || is_name(line, start, b"runneradmin")
}

/// Whether a name that is not allowed starts at `start`. `<` starts a name so that only listed placeholders pass.
const fn is_private_name(line: &[u8], start: usize) -> bool {
  start < line.len() && (line[start] == b'<' || !ends_name(line[start])) && !is_allowed_name(line, start)
}

const fn exposed_at(line: &[u8], i: usize) -> bool {
  if let Some(start) = unix_user(line, i) {
    return is_private_name(line, start);
  }
  if let Some(start) = windows_user(line, i) {
    return is_private_name(line, start);
  }
  false
}

/// Whether `line` holds the home directory of a user whose name is not allowed.
#[must_use]
pub const fn exposes_home(line: &[u8]) -> bool {
  let mut i = 0;
  while i < line.len() {
    if exposed_at(line, i) {
      return true;
    }
    i += 1;
  }
  false
}
