// 変更されたファイルの種類から必要な検査を決める（Rust の license_checks::LicenseCheck）。
module license_check {
  var files: Set[str]
  var rust_check: bool
  var npm_check: bool

  action init = all { files' = Set(), rust_check' = false, npm_check' = false }

  action selectChecks = {
    nondet changes = Set("rust", "npm", "shared", "extra", "foreignLock", "submodule", "shrinkwrap", "docs").powerset().oneOf()
    all {
      files' = changes,
      rust_check' = (changes.contains("rust") or changes.contains("shared") or changes.contains("submodule")),
      npm_check' = (changes.contains("npm") or changes.contains("shared") or changes.contains("extra") or changes.contains("shrinkwrap") or changes.contains("foreignLock") or changes.contains("submodule")),
    }
  }

  // 手が 1 つでも any を通す。直接渡すと実行記録の手の名前が step になり、MBT が照合できない。
  action step = any { selectChecks }

  val sharedPolicy = files.contains("shared") implies (rust_check and npm_check)
  val extraPolicy = files.contains("extra") implies npm_check
  val unrelated = files.subseteq(Set("docs")) implies (not(rust_check) and not(npm_check))
  val rustManifest = files.contains("rust") implies rust_check
  val npmManifest = files.contains("npm") implies npm_check
  val rustScope = rust_check implies not(files.subseteq(Set("docs", "npm", "extra", "shrinkwrap", "foreignLock")))
  val npmScope = npm_check implies not(files.subseteq(Set("docs", "rust")))
  val shrinkwrapTrigger = files.contains("shrinkwrap") implies npm_check
  val foreignLockTrigger = files.contains("foreignLock") implies npm_check
  val submoduleTrigger = files.contains("submodule") implies (rust_check and npm_check)
  val licenseCheckInvariant = and {
    sharedPolicy, extraPolicy, unrelated, rustManifest, npmManifest, rustScope, npmScope, shrinkwrapTrigger,
    foreignLockTrigger, submoduleTrigger,
  }
}
