//! Which files a `.qnt` file imports.

/// Where the scan is in an import.
#[derive(Clone, Copy)]
enum Clause {
  /// Outside an import.
  Outside,
  /// A name has to follow: after `import`, `as`, a dot, or a colon.
  Name,
  /// The import may end here, or go on with `from`.
  Named,
  /// Inside this many parentheses of the arguments of an instance.
  Arguments(usize),
  /// The path has to follow: after `from`.
  Path,
}

/// The paths of the `from "..."` parts of the imports in `text`, in order. An `import` without `from` names a module
/// of the same file and is left out.
///
/// Reads the grammar of Quint 0.35.0. A string ends at the first quotation mark, because Quint has no escapes, and an
/// import may span lines, so its end is where the next token cannot continue it. Fails on a comment or a string that
/// does not end, and on an import that breaks off.
pub(super) fn import_sources(text: &str) -> Result<Vec<String>, String> {
  let mut sources = Vec::new();
  let mut clause = Clause::Outside;
  let mut rest = text.trim_start();
  while let Some(first) = rest.chars().next() {
    if let Some(comment) = rest.strip_prefix("//") {
      rest = comment.split_once('\n').map_or("", |(_, tail)| tail).trim_start();
      continue;
    }
    if let Some(comment) = rest.strip_prefix("/*") {
      rest = comment.split_once("*/").ok_or("コメントが閉じていない")?.1.trim_start();
      continue;
    }
    if let Some(string) = rest.strip_prefix('"') {
      let (value, tail) = string.split_once('"').ok_or("文字列が閉じていない")?;
      clause = match clause {
        | Clause::Path => {
          sources.push(value.to_owned());
          Clause::Outside
        },
        | Clause::Name => return Err("import の名前がない".to_owned()),
        | Clause::Arguments(depth) => Clause::Arguments(depth),
        | Clause::Outside | Clause::Named => Clause::Outside,
      };
      rest = tail.trim_start();
      continue;
    }
    let is_word = |c: char| c.is_alphanumeric() || c == '_';
    let end = if is_word(first) { rest.find(|c| !is_word(c)).unwrap_or(rest.len()) } else { first.len_utf8() };
    let (token, tail) = rest.split_at(end);
    clause = clause.next(token, is_word(first))?;
    rest = tail.trim_start();
  }
  match clause {
    | Clause::Outside | Clause::Named => Ok(sources),
    | Clause::Name | Clause::Arguments(_) | Clause::Path => Err("import が途中で終わっている".to_owned()),
  }
}

impl Clause {
  /// The state after a token that is neither a comment nor a string.
  fn next(self, token: &str, is_word: bool) -> Result<Self, String> {
    Ok(match (self, token) {
      | (Self::Path, _) => return Err("import の from の後にパスがない".to_owned()),
      | (Self::Arguments(depth), "(") => Self::Arguments(depth + 1),
      | (Self::Arguments(1), ")") => Self::Named,
      | (Self::Arguments(depth), ")") => Self::Arguments(depth - 1),
      | (Self::Arguments(depth), _) => Self::Arguments(depth),
      | (Self::Name, ":") | (Self::Named, "." | ":" | "as") => Self::Name,
      | (Self::Name, "*") => Self::Named,
      | (Self::Name, _) if is_word => Self::Named,
      | (Self::Name, _) => return Err("import の名前がない".to_owned()),
      | (Self::Named, "(") => Self::Arguments(1),
      | (Self::Named, "from") => Self::Path,
      | (Self::Outside | Self::Named, "import") => Self::Name,
      | (Self::Outside | Self::Named, _) => Self::Outside,
    })
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn reads_every_form_of_import() {
    let text = r#"
      // import a.* from "./commented"
      /* import b.* from "./blocked" */
      module m {
        import types.* from "./types"
        import graph.Edge from
          // 改行とコメントを挟む
          "../shared/graph.qnt"
        import counter(N = 3).* from "./counter"
        import inner.*
        pure val text = "from ./text"
        pure val from_list = List("from", "./list")
      }
    "#;
    assert_eq!(import_sources(text), Ok(vec!["./types".into(), "../shared/graph.qnt".into(), "./counter".into()]));
  }

  #[test]
  fn rejects_what_does_not_end() {
    for broken in [
      "/* open",
      "val a = \"open",
      "import a.* from",
      "import a.* from types\nval x = 1",
      "import",
      "import a.",
      "import a(N = 1",
      "import \"./a\"",
      "val a = \"x\"y\"",
    ] {
      assert!(import_sources(broken).is_err(), "{broken}");
    }
  }

  // Quint 0.35.0 の文字列にはエスケープがなく、"x\" はそこで閉じる。
  #[test]
  fn a_backslash_does_not_escape_the_end_of_a_string() {
    let text = r#"
      module m {
        pure val a = "x\"
        import types.* from "./types"
        // 5" wide
        pure val b = "y\"
        import graph.* from "./graph"
      }
    "#;
    assert_eq!(import_sources(text), Ok(vec!["./types".into(), "./graph".into()]));
  }

  #[test]
  fn an_import_ends_where_the_next_token_cannot_continue_it() {
    let text = r#"
      module m {
        import inner.*
        pure val a = edge.from
        import outer::inner as other
        action b = { nondet from = Set("x").oneOf() all { from == "y" } }
        import inner.* import types.*
          from "./types"
        import counter(N = size("from")).*
          from "./counter"
        import value_rules as rules from "./value_rules"
        import inner.from
        val from = 1
      }
    "#;
    assert_eq!(import_sources(text), Ok(vec!["./types".into(), "./counter".into(), "./value_rules".into()]));
  }
}
