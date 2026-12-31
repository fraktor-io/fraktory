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
