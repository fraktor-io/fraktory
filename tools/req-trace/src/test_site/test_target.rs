//! Whether a test target compiles a file.

use std::{
  collections::BTreeMap,
  fs,
  path::{Component, Path, PathBuf},
};

/// Whether a test target compiles the file: a file right under a `tests` directory, the `main.rs` of a directory
/// under it, or a file that such a `main.rs` declares with `mod`. The `main.rs` is taken from `sources`, the source
/// files that were read, or from the disk when `--src` did not select it.
pub fn is_compiled_by_test_target(path: &Path, sources: &BTreeMap<PathBuf, String>) -> bool {
  let components: Vec<Component<'_>> = path.components().collect();
  let Some(tests) = components.iter().rposition(|component| component.as_os_str() == "tests") else {
    return false;
  };
  match &components[tests + 1..] {
    | [_] => true,
    | [_, file] if file.as_os_str() == "main.rs" => true,
    | [directory, file] => {
      let main: PathBuf = components[..=tests].iter().collect::<PathBuf>().join(directory).join("main.rs");
      let Some(module) = Path::new(file.as_os_str()).file_stem().and_then(|stem| stem.to_str()) else {
        return false;
      };
      let text = sources.get(&main).cloned().or_else(|| fs::read_to_string(&main).ok());
      text.is_some_and(|text| text.lines().any(|line| declares_module(line.trim(), module)))
    },
    | _ => false,
  }
}

fn declares_module(line: &str, module: &str) -> bool {
  let mut rest = line;
  for visibility in ["pub(crate) ", "pub "] {
    rest = rest.strip_prefix(visibility).unwrap_or(rest);
  }
  rest == format!("mod {module};")
}
