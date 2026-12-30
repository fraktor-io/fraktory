use std::{error::Error, fs, process::ExitCode};

use fraktory_tool_decision::license_checks::permits;
use serde_json::Value;
use spdx::Expression;
use toml_edit::Document;

pub fn run() -> ExitCode {
  match check() {
    | Ok(true) => ExitCode::SUCCESS,
    | Ok(false) => ExitCode::FAILURE,
    | Err(error) => {
      eprintln!("npm のライセンス検査に失敗しました。{error}");
      ExitCode::FAILURE
    },
  }
}

fn licenses(path: &str) -> Result<Vec<String>, Box<dyn Error>> {
  let config = Document::parse(fs::read_to_string(path)?)?;
  let allow = config
    .get("licenses")
    .and_then(|v| v.get("allow"))
    .and_then(|v| v.as_array())
    .ok_or_else(|| format!("{path} の licenses.allow がありません"))?
    .iter()
    .map(|v| v.as_str().map(str::to_owned).ok_or("licenses.allow に文字列以外の値があります"))
    .collect::<Result<Vec<_>, _>>()?;
  Ok(allow)
}

fn check() -> Result<bool, Box<dyn Error>> {
  crate::ci::check_license_tree()?;
  let allow = licenses("deny.toml")?;
  let dev_allow = licenses("npm-licenses.toml")?;
  let lock: Value = serde_json::from_slice(&fs::read("package-lock.json")?)?;
  if !matches!(lock.get("lockfileVersion").and_then(Value::as_u64), Some(2 | 3)) {
    return Err("package-lock.json の lockfileVersion が整数の 2 か 3 ではありません".into());
  }
  let packages = lock.get("packages").and_then(Value::as_object).ok_or("package-lock.json の packages がありません")?;
  let mut passed = true;
  for (path, package) in packages {
    if path.is_empty() {
      continue;
    }
    let license = package.get("license").and_then(Value::as_str);
    let dev = package.get("dev").and_then(Value::as_bool) == Some(true);
    let accepted = license.and_then(|s| Expression::parse(s).ok()).is_some_and(|expr| {
      expr.evaluate(|req| {
        let name = req.to_string();
        permits(allow.contains(&name), dev_allow.contains(&name), dev)
      })
    });
    if !accepted {
      eprintln!("{path} のライセンスを許可できません。{}", license.unwrap_or("記載なし、または文字列以外"));
      passed = false;
    }
  }
  Ok(passed)
}
