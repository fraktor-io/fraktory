use alloc::vec::Vec;

/// What follows an opening quote.
pub(crate) enum StringLiteral {
  Closed {
    /// The bytes between the quotes, with escapes resolved.
    value: Vec<u8>,
    /// The offset after the closing quote.
    end: usize,
  },
  Unterminated,
  InvalidEscape {
    /// The offset of the backslash.
    at: usize,
  },
}

/// The byte that `\` and `byte` stand for.
const fn unescape(byte: u8) -> Option<u8> {
  match byte {
    | b'"' => Some(b'"'),
    | b'n' => Some(b'\n'),
    | b't' => Some(b'\t'),
    | b'\\' => Some(b'\\'),
    | _ => None,
  }
}

/// Reads the string whose first byte after the opening quote is at `start`.
///
/// The string ends at the first quote that is not escaped. A line break is an ordinary byte, and so are `//` and `/*`.
pub(crate) fn read(source: &[u8], start: usize) -> StringLiteral {
  let mut value = Vec::new();
  let mut index = start;
  while index < source.len() {
    let byte = source[index];
    if byte == b'"' {
      return StringLiteral::Closed { value, end: index + 1 };
    }
    if byte == b'\\' {
      if index + 1 >= source.len() {
        return StringLiteral::Unterminated;
      }
      match unescape(source[index + 1]) {
        | Some(plain) => value.push(plain),
        | None => return StringLiteral::InvalidEscape { at: index },
      }
      index += 2;
    } else {
      value.push(byte);
      index += 1;
    }
  }
  StringLiteral::Unterminated
}

// [impl->req~attractor-dot-string-value~1]
