//! `import-domain`: adds the import of `FraktoryDomain` to the `FraktoryDot.lean` that Aeneas generated. The reason
//! the import is needed is in `docs/lean-verification.md`.

use std::{fs, path::Path, process::ExitCode};

use fraktory_tool_decision::mutate_model::Occurrence;

const USAGE: &str = "使い方: cargo xtask import-domain <Lean のファイル>";
const NEEDLE: &[u8] = b"\npublic import Aeneas\n";
const IMPORT: &[u8] = b"public import FraktoryVerification.Generated.FraktoryDomain\n";

/// Runs `cargo xtask import-domain <file>`.
pub(crate) fn run(args: &[String]) -> ExitCode {
  let [path] = args else {
    eprintln!("{USAGE}");
    return ExitCode::from(2);
  };
  match rewrite(Path::new(path)) {
    | Ok(()) => ExitCode::SUCCESS,
    | Err(error) => {
      eprintln!("import-domain: {path}: {error}");
      ExitCode::FAILURE
    },
  }
}

/// Replaces the file by a rename, so that a failure at any point leaves the original as it was.
fn rewrite(path: &Path) -> Result<(), String> {
  let source = fs::read(path).map_err(|error| format!("読めない: {error}"))?;
  let imported = with_import(&source)?;
  let temporary = path.with_extension("lean.tmp");
  fs::write(&temporary, imported).and_then(|()| fs::rename(&temporary, path)).map_err(|error| {
    let _ = fs::remove_file(&temporary);
    format!("書き換えられない: {error}")
  })
}

/// The source with `IMPORT` right after the one occurrence of `NEEDLE`. Every other byte is kept.
fn with_import(source: &[u8]) -> Result<Vec<u8>, String> {
  match Occurrence::of(source, NEEDLE) {
    | Occurrence::EmptyNeedle => Err("探す行が空".to_owned()),
    | Occurrence::Times(count) => {
      Err(format!("`public import Aeneas` の行が {count} か所に当たる（ちょうど1か所でなければならない）"))
    },
    | Occurrence::Once(at) => {
      let (before, after) = source.split_at(at + NEEDLE.len());
      Ok([before, IMPORT, after].concat())
    },
  }
}
