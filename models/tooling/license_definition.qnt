// 木の項目のうち、ルートの検査で読めるものを決める（Rust の license_checks::TreeEntry と Definition）。
// mode は git のモード。120000 はシンボリックリンク、160000 はサブモジュール。
module license_definition {
  var manifest: str
  var nested: bool
  var member: bool
  var mode: str
  var readable: bool

  action init = all { manifest' = "cargo", nested' = false, member' = false, mode' = "100644", readable' = true }

  action inspectTree = {
    nondet file = Set("cargo", "cargoLock", "package", "foreignLock", "policy", "other", "lock", "shrinkwrap").oneOf()
    nondet sub = Set(true, false).oneOf()
    nondet included = Set(true, false).oneOf()
    nondet bits = Set("100644", "100755", "120000", "160000").oneOf()
    // 定義でも許可一覧でもないファイル。許可一覧はルートのものだけを読む。
    val unread = file == "other" or (file == "policy" and sub)
    all {
      manifest' = file,
      nested' = sub,
      member' = included,
      mode' = bits,
      readable' = (bits != "160000" and (unread or (bits != "120000" and file != "foreignLock" and file != "shrinkwrap" and (not(sub) or (file == "cargo" and included))))),
    }
  }

  // 手が 1 つでも any を通す。直接渡すと実行記録の手の名前が step になり、MBT が照合できない。
  action step = any { inspectTree }

  val regular = Set("100644", "100755").contains(mode)
  val unrelated = manifest == "other" or (manifest == "policy" and nested)
  val noShrinkwrap = manifest == "shrinkwrap" implies not(readable)
  val noForeignLock = manifest == "foreignLock" implies not(readable)
  val noNestedLocks = (nested and Set("cargoLock", "package", "lock").contains(manifest)) implies not(readable)
  val noExternalCargo = (nested and manifest == "cargo" and not(member)) implies not(readable)
  val noLinkedDefinition = (mode == "120000" and not(unrelated)) implies not(readable)
  val noSubmodule = mode == "160000" implies not(readable)
  val allowMembers = (regular and nested and manifest == "cargo" and member) implies readable
  val allowRoot = (regular and not(nested) and not(Set("shrinkwrap", "foreignLock").contains(manifest))) implies readable
  val allowUnrelated = (mode != "160000" and unrelated) implies readable
  val licenseDefinitionInvariant = and {
    noShrinkwrap, noForeignLock, noNestedLocks, noExternalCargo, noLinkedDefinition, noSubmodule,
    allowMembers, allowRoot, allowUnrelated,
  }
}
