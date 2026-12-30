// 依存の定義のうち、ルートの検査で読めるものを決める（Rust の license_checks::Definition）。
module license_definition {
  var manifest: str
  var nested: bool
  var member: bool
  var readable: bool

  action init = all { manifest' = "cargo", nested' = false, member' = false, readable' = true }

  action inspectTree = {
    nondet file = Set("cargo", "cargoLock", "package", "lock", "shrinkwrap").oneOf()
    nondet sub = Set(true, false).oneOf()
    nondet included = Set(true, false).oneOf()
    all {
      manifest' = file,
      nested' = sub,
      member' = included,
      readable' = (file != "shrinkwrap" and (not(sub) or (file == "cargo" and included))),
    }
  }

  // 手が 1 つでも any を通す。直接渡すと実行記録の手の名前が step になり、MBT が照合できない。
  action step = any { inspectTree }

  val noShrinkwrap = manifest == "shrinkwrap" implies not(readable)
  val noNestedLocks = (nested and manifest != "cargo") implies not(readable)
  val noExternalCargo = (nested and manifest == "cargo" and not(member)) implies not(readable)
  val allowMembers = (nested and manifest == "cargo" and member) implies readable
  val allowRoot = (not(nested) and manifest != "shrinkwrap") implies readable
  val licenseDefinitionInvariant = and {
    noShrinkwrap, noNestedLocks, noExternalCargo, allowMembers, allowRoot,
  }
}
