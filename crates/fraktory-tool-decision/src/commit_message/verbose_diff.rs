//! Byte-level verbose diff exclusion for `commit-msg`, written with indexed `while` loops for Aeneas.

const SCISSORS_SUFFIX: &[u8] = b" ------------------------ >8 ------------------------";
const DEFAULT_PREFIX: &[u8] = b"#";

const fn is_ascii_ws(byte: u8) -> bool {
  byte == b' ' || byte == b'\t' || byte == b'\n' || byte == b'\r' || byte == 0x0C
}

const fn is_hex_digit(byte: u8) -> bool {
  (byte >= b'0' && byte <= b'9') || (byte >= b'a' && byte <= b'f')
}

const fn is_ascii_alpha(byte: u8) -> bool {
  (byte >= b'a' && byte <= b'z') || (byte >= b'A' && byte <= b'Z')
}

const fn is_auto_comment_char(byte: u8) -> bool {
  matches!(byte, b'#' | b';' | b'@' | b'!' | b'$' | b'%' | b'^' | b'&' | b'|' | b':')
}

const fn eq_at(bytes: &[u8], at: usize, end: usize, pat: &[u8]) -> bool {
  if at > end || end > bytes.len() || end - at < pat.len() {
    return false;
  }
  let mut i = 0;
  while i < pat.len() {
    if bytes[at + i] != pat[i] {
      return false;
    }
    i += 1;
  }
  true
}

const fn eq_range(bytes: &[u8], start: usize, end: usize, pat: &[u8]) -> bool {
  start <= end && end <= bytes.len() && end - start == pat.len() && eq_at(bytes, start, end, pat)
}

const fn ends_with_pat(bytes: &[u8], start: usize, end: usize, pat: &[u8]) -> bool {
  start <= end && end <= bytes.len() && end - start >= pat.len() && eq_at(bytes, end - pat.len(), end, pat)
}

const fn ranges_equal(bytes: &[u8], a_start: usize, b_start: usize, len: usize) -> bool {
  if a_start > bytes.len() || b_start > bytes.len() || bytes.len() - a_start < len || bytes.len() - b_start < len {
    return false;
  }
  let mut i = 0;
  while i < len {
    if bytes[a_start + i] != bytes[b_start + i] {
      return false;
    }
    i += 1;
  }
  true
}

const fn find_newline(bytes: &[u8], from: usize) -> usize {
  let mut i = from;
  while i < bytes.len() {
    if bytes[i] == b'\n' {
      return i;
    }
    i += 1;
  }
  bytes.len()
}

const fn line_content_end(bytes: &[u8], start: usize, nl: usize) -> usize {
  if nl > start && nl <= bytes.len() && bytes[nl - 1] == b'\r' {
    nl - 1
  } else {
    nl
  }
}

const fn is_valid_unquoted_path(bytes: &[u8], start: usize, end: usize) -> bool {
  if start >= end || end > bytes.len() || is_ascii_ws(bytes[start]) || is_ascii_ws(bytes[end - 1]) {
    return false;
  }
  let mut i = start;
  while i < end {
    if bytes[i] == b'"' {
      return false;
    }
    i += 1;
  }
  true
}

const fn parse_quoted_token(bytes: &[u8], start: usize, end: usize) -> Option<usize> {
  if start >= end || end > bytes.len() || bytes[start] != b'"' {
    return None;
  }
  let mut i = start + 1;
  let mut escaped = false;
  while i < end {
    let byte = bytes[i];
    if escaped {
      escaped = false;
    } else if byte == b'\\' {
      escaped = true;
    } else if byte == b'"' {
      if i > start + 1 {
        return Some(i + 1);
      }
      return None;
    }
    i += 1;
  }
  None
}

const fn starts_with_prefix_slash(bytes: &[u8], start: usize, end: usize) -> bool {
  start <= end
    && end <= bytes.len()
    && end - start >= 3
    && is_ascii_alpha(bytes[start])
    && bytes[start + 1] == b'/'
    && !is_ascii_ws(bytes[start + 2])
}

const fn has_single_space_split(bytes: &[u8], start: usize, end: usize) -> bool {
  let mut i = start;
  let mut spaces = 0usize;
  let mut space_at = 0usize;
  while i < end {
    if bytes[i] == b' ' {
      spaces += 1;
      space_at = i;
    }
    i += 1;
  }
  spaces == 1 && is_valid_unquoted_path(bytes, start, space_at) && is_valid_unquoted_path(bytes, space_at + 1, end)
}

const fn has_prefix_slash_split(bytes: &[u8], start: usize, end: usize) -> bool {
  if !starts_with_prefix_slash(bytes, start, end) {
    return false;
  }
  let mut i = start + 1;
  while i < end {
    if bytes[i] == b' '
      && is_valid_unquoted_path(bytes, start, i)
      && starts_with_prefix_slash(bytes, i + 1, end)
      && is_valid_unquoted_path(bytes, i + 1, end)
    {
      return true;
    }
    i += 1;
  }
  false
}

const fn has_right_quoted_split(bytes: &[u8], start: usize, end: usize) -> bool {
  let mut i = start;
  while i + 1 < end {
    if bytes[i] == b' ' && bytes[i + 1] == b'"' && is_valid_unquoted_path(bytes, start, i) {
      if let Some(after) = parse_quoted_token(bytes, i + 1, end) {
        if after == end {
          return true;
        }
      }
    }
    i += 1;
  }
  false
}

const fn is_two_diff_paths(bytes: &[u8], start: usize, end: usize) -> bool {
  if start >= end || end > bytes.len() || is_ascii_ws(bytes[start]) || is_ascii_ws(bytes[end - 1]) {
    return false;
  }
  if bytes[start] == b'"' {
    let Some(after_first) = parse_quoted_token(bytes, start, end) else {
      return false;
    };
    if after_first >= end || bytes[after_first] != b' ' {
      return false;
    }
    let second_start = after_first + 1;
    if second_start >= end {
      return false;
    }
    if bytes[second_start] == b'"' {
      return match parse_quoted_token(bytes, second_start, end) {
        | Some(after_second) => after_second == end,
        | None => false,
      };
    }
    return is_valid_unquoted_path(bytes, second_start, end);
  }
  if bytes[end - 1] == b'"' {
    return has_right_quoted_split(bytes, start, end);
  }
  if has_single_space_split(bytes, start, end) {
    return true;
  }
  let len = end - start;
  if len % 2 == 1 {
    let half = len / 2;
    let mid = start + half;
    if bytes[mid] == b' ' && ranges_equal(bytes, start, mid + 1, half) && is_valid_unquoted_path(bytes, start, mid) {
      return true;
    }
  }
  has_prefix_slash_split(bytes, start, end)
}

const fn is_git_diff_header(bytes: &[u8], start: usize, end: usize) -> bool {
  if eq_at(bytes, start, end, b"diff --cc ") {
    return end - start > 10;
  }
  if eq_at(bytes, start, end, b"diff --combined ") {
    return end - start > 16;
  }
  if eq_at(bytes, start, end, b"diff --git ") {
    return is_two_diff_paths(bytes, start + 11, end);
  }
  false
}

const fn is_git_diff_meta_line(bytes: &[u8], start: usize, end: usize) -> bool {
  eq_at(bytes, start, end, b"index ")
    || eq_at(bytes, start, end, b"new file mode ")
    || eq_at(bytes, start, end, b"deleted file mode ")
    || eq_at(bytes, start, end, b"old mode ")
    || eq_at(bytes, start, end, b"new mode ")
    || eq_at(bytes, start, end, b"mode ")
    || eq_at(bytes, start, end, b"similarity index ")
    || eq_at(bytes, start, end, b"dissimilarity index ")
    || eq_at(bytes, start, end, b"rename from ")
    || eq_at(bytes, start, end, b"copy from ")
    || eq_at(bytes, start, end, b"Binary files ")
    || eq_at(bytes, start, end, b"--- ")
}

const fn is_hex_oid(bytes: &[u8], start: usize, end: usize) -> bool {
  if start > end || end > bytes.len() || end - start < 7 || end - start > 64 {
    return false;
  }
  let mut i = start;
  while i < end {
    if !is_hex_digit(bytes[i]) {
      return false;
    }
    i += 1;
  }
  true
}

const fn strip_submodule_tag(bytes: &[u8], start: usize, end: usize) -> usize {
  if ends_with_pat(bytes, start, end, b" (rewind)") {
    return end - 9;
  }
  if ends_with_pat(bytes, start, end, b" (new commits)") {
    return end - 14;
  }
  if ends_with_pat(bytes, start, end, b" (commits not present)") {
    return end - 22;
  }
  if ends_with_pat(bytes, start, end, b" (untracked content)") {
    return end - 20;
  }
  if ends_with_pat(bytes, start, end, b" (modified content)") {
    return end - 19;
  }
  end
}

const fn find_last_space(bytes: &[u8], start: usize, end: usize) -> Option<usize> {
  if start >= end || end > bytes.len() {
    return None;
  }
  let mut i = end;
  while i > start {
    i -= 1;
    if bytes[i] == b' ' {
      return Some(i);
    }
  }
  None
}

const fn find_double_dot(bytes: &[u8], start: usize, end: usize) -> Option<usize> {
  if start >= end || end > bytes.len() {
    return None;
  }
  let mut i = start;
  while i + 1 < end {
    if bytes[i] == b'.' && bytes[i + 1] == b'.' {
      return Some(i);
    }
    i += 1;
  }
  None
}

const fn is_submodule_diff_header(bytes: &[u8], start: usize, end: usize) -> bool {
  if !eq_at(bytes, start, end, b"Submodule ") || end <= start + 10 || bytes[end - 1] != b':' {
    return false;
  }
  let body_start = start + 10;
  let body_end = strip_submodule_tag(bytes, body_start, end - 1);
  let Some(space) = find_last_space(bytes, body_start, body_end) else {
    return false;
  };
  if !is_valid_unquoted_path(bytes, body_start, space) {
    return false;
  }
  let range_start = space + 1;
  let Some(dots) = find_double_dot(bytes, range_start, body_end) else {
    return false;
  };
  let after_dots = dots + 2;
  let new_start = if after_dots < body_end && bytes[after_dots] == b'.' { after_dots + 1 } else { after_dots };
  is_hex_oid(bytes, range_start, dots) && is_hex_oid(bytes, new_start, body_end)
}

const fn is_submodule_diff_next_line(bytes: &[u8], start: usize, end: usize) -> bool {
  eq_at(bytes, start, end, b"  > ")
    || eq_at(bytes, start, end, b"  < ")
    || is_git_diff_header(bytes, start, end)
    || is_submodule_diff_header(bytes, start, end)
}

const fn is_comment_line(bytes: &[u8], start: usize, end: usize, prefix: &[u8], auto_byte: u8, use_auto: bool) -> bool {
  if start >= end || end > bytes.len() {
    return false;
  }
  if use_auto {
    bytes[start] == auto_byte && (end - start == 1 || bytes[start + 1] == b' ' || bytes[start + 1] == b'\t')
  } else {
    eq_at(bytes, start, end, prefix)
      && (end - start == prefix.len() || bytes[start + prefix.len()] == b' ' || bytes[start + prefix.len()] == b'\t')
  }
}

const fn match_scissors_line(bytes: &[u8], start: usize, end: usize, prefix: &[u8], auto_comment: bool) -> Option<u8> {
  if !ends_with_pat(bytes, start, end, SCISSORS_SUFFIX) {
    return None;
  }
  let p_end = end - SCISSORS_SUFFIX.len();
  if auto_comment {
    if p_end == start + 1 && is_auto_comment_char(bytes[start]) {
      Some(bytes[start])
    } else {
      None
    }
  } else if eq_range(bytes, start, p_end, prefix) {
    Some(0)
  } else {
    None
  }
}

const fn find_verbose_diff_start(
  bytes: &[u8],
  from: usize,
  prefix: &[u8],
  auto_byte: u8,
  use_auto: bool,
) -> Option<usize> {
  let mut offset = from;
  while offset < bytes.len() {
    let nl = find_newline(bytes, offset);
    let content_end = line_content_end(bytes, offset, nl);
    let next_offset = if nl < bytes.len() { nl + 1 } else { bytes.len() };
    if is_git_diff_header(bytes, offset, content_end) {
      if next_offset < bytes.len() {
        let next_nl = find_newline(bytes, next_offset);
        let next_end = line_content_end(bytes, next_offset, next_nl);
        if is_git_diff_meta_line(bytes, next_offset, next_end) {
          return Some(offset);
        }
      }
      return None;
    }
    if is_submodule_diff_header(bytes, offset, content_end) {
      if next_offset < bytes.len() {
        let next_nl = find_newline(bytes, next_offset);
        let next_end = line_content_end(bytes, next_offset, next_nl);
        if is_submodule_diff_next_line(bytes, next_offset, next_end) {
          return Some(offset);
        }
      }
      return None;
    }
    if !is_comment_line(bytes, offset, content_end, prefix, auto_byte, use_auto) {
      return None;
    }
    offset = next_offset;
  }
  None
}

const fn checked_message_len_with_prefix(message: &[u8], prefix: &[u8], auto_comment: bool) -> usize {
  let mut offset = 0;
  while offset < message.len() {
    let nl = find_newline(message, offset);
    let content_end = line_content_end(message, offset, nl);
    let next_offset = if nl < message.len() { nl + 1 } else { message.len() };
    if let Some(auto_byte) = match_scissors_line(message, offset, content_end, prefix, auto_comment) {
      if let Some(diff_offset) = find_verbose_diff_start(message, next_offset, prefix, auto_byte, auto_comment) {
        return diff_offset;
      }
    }
    offset = next_offset;
  }
  message.len()
}

/// Returns the byte length of `message` that `commit-msg` must validate, excluding only a strict
/// `git commit -v` / `-vv` diff block after a matching scissors line.
///
/// The scissors line itself, its guidance comments, and all other `#` lines stay inside the returned
/// prefix (fail-closed). When `auto_comment` is `true`, any candidate byte from Git's
/// `core.commentChar=auto` set (`#;@!$%^&|:`) is matched on the scissors line and following comment
/// lines. Otherwise `comment_prefix` is matched literally (defaulting to `#` when empty).
#[must_use]
pub const fn checked_message_len(message: &[u8], comment_prefix: &[u8], auto_comment: bool) -> usize {
  if comment_prefix.is_empty() {
    checked_message_len_with_prefix(message, DEFAULT_PREFIX, auto_comment)
  } else {
    checked_message_len_with_prefix(message, comment_prefix, auto_comment)
  }
}
