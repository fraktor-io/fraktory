// 1 つの SPDX 要求を、許可の区分と開発用の依存かどうかで許可するかを決める（Rust の license_checks::permits）。
module license_permits {
  var kind: str
  var development: bool
  var accepted: bool

  action init = all { kind' = "other", development' = false, accepted' = false }

  action evaluate = {
    nondet license = Set("common", "dev", "other").oneOf()
    nondet dev = Set(true, false).oneOf()
    all {
      kind' = license,
      development' = dev,
      accepted' = (license == "common" or (dev and license == "dev")),
    }
  }

  // 手が 1 つでも any を通す。直接渡すと実行記録の手の名前が step になり、MBT が照合できない。
  action step = any { evaluate }

  val neverUnknown = kind == "other" implies not(accepted)
  val noDevInProduction = (kind == "dev" and not(development)) implies not(accepted)
  val allowCommon = kind == "common" implies accepted
  val allowDev = (kind == "dev" and development) implies accepted
  val licensePermitsInvariant = and {
    neverUnknown, noDevInProduction, allowCommon, allowDev,
  }
}
