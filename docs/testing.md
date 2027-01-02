# Quint Connect を使ったテスト

Quint Connect は、Quint のモデルから生成した操作列を Rust で再生し、各操作後の状態が一致するかを検証するテスト用ライブラリです。

## テストの方針

例のテストと PBT（proptest）だけで済ませず、参照モデルを書けるところでは MBT（Quint Connect）も使います。

テストが壊れた版を見分けるかは、変異の検査で確かめることも考えます。`.qnt` の変異検査（後述の「モデルの変異検査」）は、Quint の不変条件と MBT が壊したモデルを見分けるかを確かめます。cargo-mutants は、テストが本番コードの変更を見分けるかを確かめます。TAKT の検査ゲートでは、`mise run mutants-diff` で差分に当たる変異だけを流します。

重い検査は、通常の CI と起動のタイミングを分けます。`ci.yml` では、標本の定数と到達状態の範囲の全状態検査（Veil）は PR・`merge_group` で関係するファイルが変わったときだけ動かします。`.qnt` の重い Apalache 変異検査（`qnt-mutants-plan` → 動的マトリクス `qnt-mutants` → Anti-skip ゲート `qnt-mutants-gate`）は `pull_request`・`merge_group` では起動せず、PR で確かめるのは `Quint models` 内の定義整合・変異後型検査（`check-mutant-definitions`）までとします。実際の変異実行は `push: main`・手動 `workflow_dispatch`（`jobs=qnt-mutants` または `all`）および週1回の検査（`verification-weekly.yml` の `schedule`: `mutations-plan` → `mutations`）で担保します。ランダム種の MBT、キャッシュなしの Lean 検証、および `quint-lean-mutants` などの深い検査も `verification-weekly.yml` で動かしています。

手段ごとの分担（何をどの手段で守るか）は、TAKT の policy の正本 `prompts/policies/testing.md` にあります。

## 準備と実行

リポジトリのルートで、mise を使って Node.js と Quint をインストールします。使用するバージョンは `mise.toml` に指定しています。Rust は `rust-toolchain.toml` に従って安定版を使用します。

```sh
mise trust
mise install
mise run test-model
```

`test-model` は `check-model`（25 件の `.qnt` の型検査）のあとに、24 件の Rust の結合テスト（MBT）を実行します。ワークスペース全体のテストは次のコマンドで実行できます。

```sh
mise exec -- cargo test --workspace --locked
```

### Quint モデル・MBT・変異検査スイート一覧

`mise.toml`・`models/`・`xtask/src/quint_verify.rs` で管理している現行スイートは次の 24 モデル（型検査対象は参照専用の `models/attractor/types.qnt` を含め 25 ファイル、Apalache 検査は 26 件、変異検査定義は 21 件）です。

| モデル | MBT スイート（`test-model` / `test-model-random`） | Apalache 不変条件検査（`verify-model`） | 変異検査定義（`mutate-model`） |
| --- | --- | --- | --- |
| `models/attractor/value_rules.qnt`（`types.qnt` を参照） | `fraktory-domain` `value_rules_mbt`（種 `42`・32×16 / 200×32） | `valueRulesInvariant`（`--max-steps 5`、別途標本の定数と到達状態の範囲の全状態検査（Veil）） | `models/attractor/value_rules.mutants.json` |
| `models/attractor/graph.qnt`（`types.qnt` と `value_rules.qnt` を参照） | `fraktory-domain` `graph_mbt`（種 `42`・32×16 / 200×32） | `graphInvariant`（`--max-steps 1`） | `models/attractor/graph.mutants.json` |
| `models/attractor/dot.qnt`（`types.qnt` と `value_rules.qnt` を参照） | `fraktory-dot` `dot_mbt`（種 `42`・32×16 / 200×32） | `dotInvariant`（`--max-steps 1`） | `models/attractor/dot.mutants.json` |
| `models/attractor/pipeline.qnt`（`types.qnt` と `graph.qnt` を参照） | `fraktory-domain` `pipeline_mbt`（種 `42`・32×16 / 200×32） | `pipelineReachabilityInvariant`、`pipelineRulesInvariant`（どちらも `--max-steps 1`） | なし |
| `models/tooling/gate.qnt` | `fraktory-tool-decision` `gate_mbt`（種 `42`・32×16 / 200×32） | `gateInvariant`（`--max-steps 5`）、`gateInductive`（`--inductive-invariant`） | `models/tooling/gate.mutants.json` |
| `models/tooling/mutate_model.qnt` | `fraktory-tool-decision` `mutate_model_mbt`（種 `42`・32×16 / 200×32） | `mutateModelInductive`（`--inductive-invariant`） | `models/tooling/mutate_model.mutants.json` |
| `models/tooling/mutate_model_shard.qnt` | `fraktory-tool-decision` `mutate_model_shard_mbt`（種 `42`・32×16 / 200×32） | `mutateModelShardInvariant`（`--max-steps 1`） | `models/tooling/mutate_model_shard.mutants.json` |
| `models/tooling/mutate_model_trace_order.qnt` | `fraktory-tool-decision` `mutate_model_trace_order_mbt`（種 `42`・32×16 / 200×32） | `mutateModelTraceOrderInvariant`（`--max-steps 1`） | `models/tooling/mutate_model_trace_order.mutants.json` |
| `models/tooling/merge_pr.qnt` | `fraktory-tool-decision` `merge_pr_mbt`（種 `42`・32×16 / 200×32） | `mergePrInvariant`（`--max-steps 5`） | `models/tooling/merge_pr.mutants.json` |
| `models/tooling/workflow_ops.qnt` | `fraktory-tool-decision` `workflow_ops_mbt`（種 `42`・32×16 / 200×16） | `workflowOpsInvariant`（`--max-steps 1`） | `models/tooling/workflow_ops.mutants.json` |
| `models/tooling/workflow_ci.qnt` | `fraktory-tool-decision` `workflow_ci_mbt`（種 `42`・32×16 / 200×16） | `workflowCiInvariant`（`--max-steps 1`） | なし |
| `models/tooling/workflow_gate_veil.qnt` | `fraktory-tool-decision` `workflow_gate_veil_mbt`（種 `42`・32×16 / 200×16） | `workflowGateVeilInvariant`（`--max-steps 1`） | `models/tooling/workflow.mutants.json` |
| `models/tooling/quint_changes.qnt` | `fraktory-tool-decision` `quint_changes_mbt`（種 `42`・64×32 / 200×32） | `quintChangesInvariant`（`--max-steps 1`） | `models/tooling/quint_changes.mutants.json` |
| `models/tooling/security_weekly.qnt` | `fraktory-tool-decision` `security_weekly_mbt`（種 `42`・32×32 / 200×32） | `securityWeeklyInvariant`（`--max-steps 1`） | なし |
| `models/tooling/local_gate.qnt` | `fraktory-tool-decision` `local_gate_mbt`（種 `42`・32×32 / 200×32） | `localGateInvariant`（`--max-steps 1`） | `models/tooling/local_gate.mutants.json` |
| `models/tooling/bug_pr_mbt.qnt` | `fraktory-tool-decision` `bug_pr_mbt_mbt`（種 `42`・32×32 / 200×32） | `bugPrMbtInvariant`（`--max-steps 1`） | `models/tooling/bug_pr_mbt.mutants.json` |
| `models/tooling/main_failure_issue.qnt` | `fraktory-tool-decision` `main_failure_issue_mbt`（種 `42`・64×32 / 200×32） | `mainFailureIssueInvariant`（`--max-steps 1`） | `models/tooling/main_failure_issue.mutants.json` |
| `models/tooling/req_trace.qnt` | `fraktory-tool-decision` `req_trace_mbt`（種 `0x11206`・40×25 / 200×30） | `reqTraceInvariant`（`--max-steps 1`） | `models/tooling/req_trace.mutants.json` |
| `models/tooling/quint_lean.qnt` | `fraktory-tool-decision` `quint_lean_mbt`（種 `0x11207`・40×25 / 200×30） | `quintLeanInvariant`（`--max-steps 1`） | `models/tooling/quint_lean.mutants.json` |
| `models/tooling/license_permits.qnt` | `fraktory-tool-decision` `license_permits_mbt`（種 `0x207`・32×16 / 200×16） | `licensePermitsInvariant`（`--max-steps 1`） | `models/tooling/license_permits.mutants.json` |
| `models/tooling/license_check.qnt` | `fraktory-tool-decision` `license_check_mbt`（種 `0x207`・32×16 / 200×16） | `licenseCheckInvariant`（`--max-steps 1`） | `models/tooling/license_check.mutants.json` |
| `models/tooling/license_definition.qnt` | `fraktory-tool-decision` `license_definition_mbt`（種 `0x207`・32×16 / 200×16） | `licenseDefinitionInvariant`（`--max-steps 1`） | `models/tooling/license_definition.mutants.json` |
| `models/tooling/package_cohesion.qnt` | `fraktory-tool-decision` `package_cohesion_mbt`（種 `42`・32×32 / 200×32） | `packageCohesionInvariant`（`--max-steps 1`） | `models/tooling/package_cohesion.mutants.json` |
| `models/tooling/package_cohesion_limits.qnt` | `fraktory-tool-decision` `package_cohesion_limits_mbt`（種 `42`・32×32 / 200×32） | `packageCohesionLimitsInvariant`（`--max-steps 1`） | `models/tooling/package_cohesion_limits.mutants.json` |

## GitHub Actions で実行する検査

`main` への変更提案（`pull_request` の `opened`・`synchronize`・`reopened`）およびマージキュー（`merge_group` の `checks_requested`）では、`main-pr-ci.yml`（`Main PR CI`）が `ci.yml`（`CI`）を呼び出し、並列 5 ジョブの結果を `Fraktory CI Gate`（`cargo xtask ci-gate`）へ集約します。`pull_request`・`merge_group` ともに `qnt-mutants-plan`・`qnt-mutants`・`qnt-mutants-gate` を起動せず（変異実行は `push: main`・週次 `Verification Weekly`・手動 `workflow_dispatch` の動的シャーディング専用）、`Rust checks`・`Quint models`・`Veil full-state check`・`Aislop`・`Lean proofs` の 5 ジョブすべてが `success` であることが必須です。各実行ジョブに 80% 時間枠マージン警告（`cargo xtask ci-time-margin`）を配置し、`workflow_dispatch` の `inputs.jobs` で単一ジョブ群の手動実行もできます（ワークフロー全体の詳細は [tooling.md](tooling.md) を参照してください）。

| ジョブ名（ID / timeout） | 主な検査内容 |
| --- | --- |
| `Rust checks`（`check` / 18 分） | pre-push フックの試験（[git-hooks.md](git-hooks.md)）、`ci-checkout`（PR テストマージと `merge_group` 第 1 親検証）、PR とマージキューで依存の定義か許可一覧が変わった場合のライセンス検査、TAKT 生成物・ゲート・マージ・変異変更判定の各テスト、`cargo fmt --all --check`、`cargo clippy --workspace --all-targets --locked -- -D warnings`、`no_std` クロスビルド検査（`fraktory-domain`・`fraktory-dot`・`fraktory-tool-decision`・`quint-lean` の `thumbv7em-none-eabi`）、syn-check 14 規則の検査・負の対照（17 ケース、11 規則）と抑制禁止・base 差分検査（`cargo xtask syn-check-guard`、[syn-check.md](syn-check.md)）、要求トレーサビリティ負の対照と検査（`mise run trace-requirements`）、Attractor 仕様節照合（`mise run check-attractor-spec-sections`）、形式検証証跡検査（`cargo xtask formal-evidence`）、ワークスペース全体のテスト（`cargo test --workspace --locked`、MBT 24 スイートを含む）、変異トレース読込順一意性検査（`cargo xtask check-mutant-trace-order`、PR・`merge_group` は変更定義のみ、`push: main` は全定義） |
| `Quint models`（`quint` / 25 分） | `mise run check-model`（25 ファイルの型検査）、`cargo xtask verify-model --changed`（26 件の Apalache 不変条件検査。`pull_request` と `merge_group` では、変わったモデルとそれを `import` するモデルの検査だけを流し、ほかのイベントでは全件を流す。選び方は「Quint のモデルの検査を選ぶ判断」にある。GitHub Actions 上では既定 3 並列、`apalache` キャッシュ鍵は `Resolve Quint version` で抽出した Quint 固定バージョンを使用）、`cargo xtask check-qnt-reserved`（`val invariant` 予約語衝突の拒否）、`mise run check-mutant-definitions`（`models/` 配下のすべての `*.mutants.json` の構文・対象一致・変異後 `quint typecheck`） |
| `Veil full-state check`（`veil` / 35 分） | `models/attractor/value_rules.qnt`（参照先の `models/attractor/types.qnt` を含む）の `valueRulesInvariant` を対象とした、標本の定数と到達状態の範囲の全状態検査（Veil、`cargo xtask veil-check`、Lean `v4.35.0`・mathlib なし）。ジョブ内の `cargo xtask veil-changes` で対象ファイルの変更を判定し、`pull_request`・`merge_group` で対象外変更のときだけスキップして終了コード 0（`outputs.check-result=success`）で閉じ、`push`・`workflow_dispatch`・base 不明時は Fail Closed で実行する。これは標本の定数と到達状態の範囲の全状態検査（Veil）であり、Lean カーネル証明とは厳格に区別する |
| `Quint model mutations plan` / `Quint model mutations (shard i/N)` / `Quint model mutations gate`（`qnt-mutants-plan` 5 分・`qnt-mutants` 45 分・`qnt-mutants-gate` 5 分） | `pull_request`・`merge_group` では起動せず、`push: main` および手動 `workflow_dispatch`（`jobs=all` または `jobs=qnt-mutants`）で起動する。`cargo xtask mutate-model-plan` が `models/**/*.mutants.json` を探索して重み付き LPT で動的シャード分割（既定 4 シャード、`vars.QUINT_MUTATION_SHARDS` で 1〜16 調整可能）し、`qnt-mutants` が `apalache` キャッシュ（Quint 固定バージョン鍵）付きで `cargo xtask mutate-model --shard "$SHARD_INDEX/$SHARD_COUNT"` を並列実行、最後に `qnt-mutants-gate`（`cargo xtask mutate-model-gate`）が計画成功・非空シャード数・全シャード成功を Anti-skip 検証する（週次 `schedule` は `verification-weekly.yml` の `mutations-plan` → `mutations` が Apalache キャッシュなしで全件を実行する） |
| `Aislop`（`aislop` / 15 分） | `npm ci --ignore-scripts` と `npm run check:aislop` によるコード検査 |
| `Lean proofs`（`lean` / 30 分） | `cargo xtask lean-changes` で変更を判定し、`mise run quint-lean check`、`mise run verify-lean check-generated`、`mise run lean-build`、`mise run lean-audit`、`mise run quint-lean itf` を実行し、最終番兵ステップ `lean_gate` で合否を統合する（[lean-verification.md](lean-verification.md)） |

依存のライセンスの検査は、PR とマージキューでは `Rust checks`（`ci.yml`）の必須の手順です。依存の定義か許可一覧が変わったときに `cargo xtask ci-licenses` が流します。`Cargo Deny`（`cargo-deny.yml`）は必須の検査とは別のワークフローです。関係するファイルを変えた PR では `mise run deny-other` でライセンス以外（既知の脆弱性、禁止するクレート、取得元）を検査します。毎日の定期実行と手動の起動では `mise run deny` でライセンスも検査し、続けて `BUSL-1.1` の見本を拒否すること（`deny-fixture`）を確かめます。コード断片の検査（`SCANOSS`）は CI に入れていません。外部（公開の OSSKB）への送信なので、メンテナが指示したときだけ手動で起動します。流し方は [license-policy.md](license-policy.md) にあります。

Aislop の検査を手元で実行するには、`mise install` のあとに次を実行します。

```sh
mise exec -- npm ci --ignore-scripts
mise exec -- npm run check:aislop
```

Aislop が依存する `tar` は、既知の脆弱性を修正した版に固定しています。

## Attractor の値オブジェクトのテスト

`fraktory_domain::attractor` の値オブジェクトは、次の3つで検査します。設計は [attractor-vo-enums.md](design/attractor-vo-enums.md)（enum の5つ）、[attractor-vo-numbers.md](design/attractor-vo-numbers.md)（`EdgeWeight`、`MaxRetries`、`Timeout`）、[attractor-vo-node-id.md](design/attractor-vo-node-id.md)（`NodeId`）にあります。

- `crates/fraktory-domain/tests/` の型ごとのファイル（`shape.rs` など。名前の表で受理する7つの型は、名前の補助を共有するため `tests/names/` にまとめている）は、例のテストと proptest による性質のテストです。`parse` と `Display` の往復、名前の表にない文字列の拒否、任意の文字列でパニックしないことを確かめます。数値の3つ（`edge_weight.rs`、`max_retries.rs`、`timeout.rs`）では、先頭の0や符号の書き方を変えた文字列の受理、1か所だけ壊した文字列の拒否の理由、範囲の外の値の拒否、`Timeout` の値の往復と一番大きい単位での書き戻しも確かめます。`node_id.rs` では、規則に合う文字列の受理と同じ文字列への書き戻し、先頭の文字と途中の文字の拒否の理由と位置（0 から数えた文字の位置）を、範囲の両端とすぐ外の文字、ASCII でない文字で確かめます。テストの側の規則の判定は、本番がバイトで検査するのと独立に、`char` 単位で書いています。proptest が失敗した入力を保存する `crates/fraktory-domain/proptest-regressions/` はコミットします。
- `models/attractor/types.qnt` は、値オブジェクトに対応する Quint の型です。`NodeId` は `str` の型だけを置き、規則はモデルに持ちません。Quint は文字列を等しいかしか比べられないためで、規則はプロパティベーステストと Lean の証明（[lean-verification.md](lean-verification.md)）で守ります。
- `models/attractor/value_rules.qnt` は、次の規則の参照モデルです。`crates/fraktory-domain/tests/value_rules_mbt.rs` の `Driver` が、モデルの選んだ綴りを必ず本番の `parse` に通し、その結果をモデルの状態と照合します。
  - Shape から組み込みの handler への対応（仕様 §2.8）。`Shape::parse`、`Shape::handler_type`、`Display` と照合します。
  - node の `type` 属性による `shape` 由来 handler の上書き（仕様 §2.6、§2.8）。`Shape::parse`、`HandlerType::resolve_str`、`Display` と照合します。
  - MaxRetries から総実行回数（試す回数 + 1）。`MaxRetries::parse` と `total_attempts` と照合します。
  - Timeout の量×単位からミリ秒（u64 を超えれば `Err(Overflow)`）。`Timeout::parse` と `millis` と照合します。各単位の上限ちょうどと上限 + 1 の綴りを含みます。
  - EdgeWeight の比較。`EdgeWeight::parse` と `Ord::cmp` と照合します。

Quint には整数を文字列にする関数がないので、モデルは綴りから値への表を持ち、規則は表の値で計算します。照合に使う Quint の Rust の評価器は i64 の範囲の外の整数を扱えない（リテラルは `QNT600`、演算は `QNT601` で止まる）ため、u64 の量とミリ秒は上位と下位の32ビットに分けて持ちます。

照合のテストは乱数の種を `42` に固定し、32本の操作列を最大16ステップずつ生成します。この設定で、3つの表の綴りがすべて1回以上選ばれます。

```sh
QUINT_VERBOSE=1 mise run test-model
```

`QUINT_VERBOSE=1` を指定すると、再生した操作と非決定的に選んだ値を表示します。

週1回の検査では、種をランダムにして200本の操作列を照合します。手元で実行するには次を使います。失敗したときは、ログに出た種を `QUINT_SEED` に指定すると再現できます。

```sh
mise run test-model-random
QUINT_SEED=0x2da5ed42 mise run test-model-random
```

## Attractor の Graph のモデル

`models/attractor/graph.qnt` は、Node の既定値と、node の並びと辺の並びから Graph を作る規則の参照モデルです。型、不変条件、Rust との対応は [attractor-graph.md](design/attractor-graph.md) にあります。`createNode` は Node の側、`createGraph` は Graph の側の値だけを新しく決め、その値はその手の入力だけで決まります。どの不変条件も片方の側だけを見るので、1手で到達できる状態を全部確かめれば足ります。必須の CI（`cargo xtask verify-model`）では `quint verify --max-steps 1 --invariant graphInvariant` で検査します。

`models/attractor/pipeline.qnt` は、node の並びと辺の並びから、開始と終端が1つずつ決まり全部の node に着ける Pipeline を作る規則の参照モデルです。型、不変条件、理由の順序は [attractor-graph.md](design/attractor-graph.md) にあります。どの変数もその手の入力だけで決まるので、1手で到達できる状態を全部確かめれば足ります。到達性の不変条件は、規則の側の探し方を使わず、辺で閉じた id の集合で書いています。必須の CI（`cargo xtask verify-model`）では `quint verify --max-steps 1` で、到達性の `pipelineReachabilityInvariant` とそれ以外の `pipelineRulesInvariant` を別々に検査します。1つにまとめると制限時間に収まらないためです。

Rust との照合とテストは、次の4つのファイルにあります。

- `crates/fraktory-domain/tests/graph_mbt.rs` の `Driver` は、モデルの選んだ値を本番の `parse` と `Node::new`、`Edge::new`、`Graph::new` に通し、モデルの状態の全項目と照合します。モデルの Graph の node は形と handler を持たないので、`Driver` が位置ごとに違う形と `type` を付け、できた Graph の node と辺が渡したものと等しいことも確かめます。並びの項目は1行で表示します。複数行に分かれると、変異検査が最初に食い違った項目の名前を読み違えるためです。
- `crates/fraktory-domain/tests/graph.rs` は、モデルの範囲の外を例と proptest で確かめます。node と辺の数、id の種類がモデルより多い並び、`NodeLabel` と `EdgeLabel` の文字の規則、Graph の中の node の形と handler を含みます。不変条件の Lean の証明は [lean-verification.md](lean-verification.md) にあります。
- `crates/fraktory-domain/tests/pipeline_mbt.rs` の `Driver` は、モデルの選んだ node と辺を本番の `parse` と `Node::new`、`Edge::new`、`Pipeline::new` に通し、モデルの状態の全項目と照合します。理由の順序と、`MultipleStarts`、`MultipleExits` の中の id の順序も、この照合で守ります。規則が `type` を読まないことも確かめるため、位置ごとに違う `type` を付けます。
- `crates/fraktory-domain/tests/pipeline.rs` は、モデルの範囲の外を例と proptest で確かめます。モデルの選び方では Pipeline がほとんど作れないので、作れる側の大きいグラフは proptest で作ります。モデルの辺の上限（3本）では作れない、2つの node を回る閉路を含む Pipeline、`PipelineError` の規則の名前と文も含みます。着けるかどうかは、本番とは別の Floyd–Warshall 法で求めて比べます。

## Attractor の DOT のモデル

`models/attractor/dot.qnt` は、DOT の文の並びから node と辺を作る規則と、最初の誤りを返す規則の参照モデルです。不変条件の意味と、対応しない構文の表し方は [attractor-dot.md](design/attractor-dot.md) にあります。`read` は0〜3個の文を1手で読み、どの変数の値もその手の入力だけで決まります。前の手の値を使わないので、1手で到達できる状態を全部確かめれば足ります。必須の CI では `quint verify --max-steps 1 --invariant dotInvariant` で検査します。`crates/fraktory-dot/tests/dot_mbt.rs` の `Driver` は、モデルの選んだ文の並びを、モデルの行番号どおりの DOT に書き出して `ParsedGraph::parse` に渡し、node、辺、最初の誤りの行と理由をモデルの状態と照合します。モデルが行だけを持つ対応しない構文には、前にある文の数ごとに違う構文を書き、その構文の理由が返ることも確かめます。

- `crates/fraktory-dot/tests/` は、DOT を読む処理のテストです（[attractor-dot.md](design/attractor-dot.md)）。`accepted.rs` は受理する書き方と読んだ結果と、それを `Graph::new` に渡した結果、`rejected.rs` は拒否する書き方ごとの行番号と理由を例で確かめます。`properties.rs` は proptest で、どのバイト列でも panic しないこと、文字列の値の往復、空白とコメントと省ける `;` が行番号のほかを変えないこと、コメントが同じ数の改行を持つ空白と同じこと、コンマを抜くと拒否することを確かめます。

## 検査ゲートの判断のテスト

TAKT の検査ゲート（`scripts/takt/gate.sh`）の判断は、`crates/fraktory-tool-decision` の `gate` モジュールにあります。組み方は [tooling.md](tooling.md) にあります。次の4つで検査します。

- `models/tooling/gate.qnt` は判断の参照モデルです。差分から各ゲートの対象を決める規則、検査の結果から Outcome を決める規則、標準エラーに出す量、`scripts/verify-lean.sh` の translate の行の読み方を持ちます。パスと translate の行は、値の規則と同じく、綴りから構造への表で持ちます。`crates/fraktory-tool-decision/tests/gate_mbt.rs` の `Driver` が、モデルの選んだ綴りと検査の結果を判断の関数に渡し、ゲートの名前、対象の有無、Outcome、理由、標準エラーのバイト数をモデルの状態と照合します。種は `42` に固定し、32本の操作列を最大16ステップずつ生成します。
- `crates/fraktory-tool-decision/tests/gate.rs` は、例のテストと、モデルの不変条件と同じ性質の proptest です。
- `crates/fraktory-tool-decision/tests/gate_shell.rs` は、#54 で移す前の `gate.sh` が使っていたコマンド（`grep -E`、`sed`、`tail | cut`、`awk`）を C ロケールで動かし、同じ入力で判断の関数と結果が一致することを proptest で確かめます。TAKT は固定コマンドに `LANG` を渡さないので、C ロケールが TAKT での動き方です。
- `xtask/tests/gate.rs` は、`mise` と `cargo` をスタブに差し替えて `cargo xtask gate` を一時リポジトリで動かし、標準出力の1語、ログ、`last-failure.txt`、終了コード、標準エラーの量を確かめます。

## 変異検査の判断のテスト

`.qnt` の変異検査（`cargo xtask mutate-model`）と、CI でそれを走らせるかの判定（`scripts/mutate-model-changes.sh` が呼ぶ `cargo xtask mutate-model-changes`）の判断は、`crates/fraktory-tool-decision` の `mutate_model` モジュールにあります。組み方は [tooling.md](tooling.md) にあります。次の5つで検査します。

- `models/tooling/mutate_model.qnt` は判断の参照モデルです。変異を拒否できたと数える判定と自己検査の対照、置き換え元がちょうど1か所に当たることの確認、cargo test の出力から最初の食い違いを読む処理、CI で走らせるかの判定を持ちます。置き換え元の文、出力の行、変更したファイルのパスは、綴りから答えへの表で持ちます。`crates/fraktory-tool-decision/tests/mutate_model_mbt.rs` の `Driver` が、モデルの選んだ宣言と観測、綴りを判断の関数に渡し、判定、対照の判定、数えた回数、読んだ action と項目、走らせるかと理由をモデルの状態と照合します。種は `42` に固定し、32本の操作列を最大16ステップずつ生成します。
- `models/tooling/mutate_model_shard.qnt` は、動的シャーディング（重み付き LPT の割当と元のソート順の列挙）と Anti-skip ゲートの判断の参照モデルです。`crates/fraktory-tool-decision/tests/mutate_model_shard_mbt.rs` の `Driver` が、モデルの選んだ重みの列、要求シャード数、計画と全シャードの結果を判断の関数に渡し、有効シャード数、割当、シャード 0 の列挙、ゲートの合否をモデルの状態と照合します。種と操作列の本数は `mutate_model_mbt` と同じです。
- `crates/fraktory-tool-decision/tests/mutate_model.rs` は、例のテストと、モデルの不変条件と同じ性質の proptest です。
- `crates/fraktory-tool-decision/tests/mutate_model_oracles.rs` は、#73 で移す前の振る舞いと比べます。`mutate-model.mjs` の `firstMismatch` と `countOccurrences` を node で動かし、生成した400の出力で `MismatchAt::read` と `Occurrence::of` の結果が一致することを確かめます。JavaScript の `\s` の空白と、`^` の行の区切り（U+2028 など）も生成に含めます。また、一時リポジトリで `git diff --name-only` に前と同じ形の pathspec を渡し、生成した300のパスで `relevant` の結果が一致することを確かめます。
- `mise run test-mutate-model-changes`（`scripts/test-mutate-model-changes.sh`）は、一時リポジトリで変更を1つずつコミットし、入口の `scripts/mutate-model-changes.sh` が走らせるか飛ばすかを、変更したファイルとイベントごとに確かめます。

## マージ工程の判断のテスト

TAKT のマージ工程（`scripts/takt/merge-pr.sh`）の判断は、`crates/fraktory-tool-decision` の `merge_pr` モジュールにあります。組み方は [tooling.md](tooling.md) にあります。次の4つで検査します。

- `models/tooling/merge_pr.qnt` は判断の参照モデルです（#65）。観測の答えから、判断が求める観測の列、固定する HEAD、理由、Outcome を決める規則を持ちます。答えの種類は Rust の列挙型の構成子と同じ綴りの文字列で持ちます。`crates/fraktory-tool-decision/tests/merge_pr_mbt.rs` の `Driver` が、モデルの選んだ答えで `decide` を最後まで進め、求めた観測の列、固定した HEAD、理由、Outcomeをモデルの状態と照合します。答えを独立に選ぶとマージの前の検査をすべて通る組はほとんど選ばれないので、モデルは手ごとに、自由に選ぶ答え（すべて、Codex のレビュー、CodeRabbit を待った時間とコメント、レビュースレッド、マージの観測だけ）を1つ決め、ほかのマージの前の答えは通るものから選びます。種は `42` に固定し、32本の操作列を最大16ステップずつ生成します。
- `crates/fraktory-tool-decision/tests/merge_pr.rs` は、例のテストと、モデルの不変条件と同じ性質の proptest です。
- `xtask/tests/merge_pr.rs` は、`gh` をスタブに差し替えて `cargo xtask merge-pr` を動かし、判断が求めた HEAD がそのまま `gh pr merge --match-head-commit` と `enqueuePullRequest` の `expectedHeadOid` に渡ることを確かめます。レビューについては、実在の PR の応答と同じ形のコメントとチェックをスタブに返させ、投稿者やアプリの見分け方、3つの待ち始めの時刻、CodeRabbit を飛ばすコメントの中身と投稿の回数、`--dry-run` が何も書かないことも確かめます。
- `scripts/takt/test-merge-pr.sh` は、`gh` のスタブで PR の状態ごとの Outcome とマージの呼び出しを確かめます。マージキューのある base（CLEAN の PR、`gh pr merge --auto` が失敗する場、GitHub がキューへの投入を拒む場、すでにキューにある PR）を含みます。

## workflow の判断のテスト

GitHub Actions の workflow の判断は、`crates/fraktory-tool-decision` の `workflow` モジュールにあります（#83。トリガ評価 `workflow::trigger` と `cargo xtask workflow-triggers` は #210 で廃止しました）。`run:` から移した判断（CI の checkout の確かめ、Lean の検査を走らせるか、`Fraktory CI Gate` の集約、マージキューの PR 番号など）です。組み方は [tooling.md](tooling.md) にあります。次の4つで検査します。

- `models/tooling/workflow_ops.qnt`（マージキューの PR 番号・コミット区間・ジョブの結果の読み取り・スイープ・`#[ignore]` 監査）、`models/tooling/workflow_ci.qnt`（CI checkout・Lean 変更判定・Wave 6 CI 実行制御）、`models/tooling/workflow_gate_veil.qnt`（Fraktory CI Gate・標本の定数と到達状態の範囲の全状態検査である Veil の変更判定・CI ジョブ選択）の 3 モデルが判断の参照モデルです（Issue #162 で Apalache の SMT 負荷を削減するために独立サブシステム単位へ分割し、重複を解消しました）。checkout の見出し、変更したファイルのパス、マージキューの ref は、綴りから答えへの表で持ちます。各 MBT ドライバ（`workflow_ops_mbt.rs`・`workflow_ci_mbt.rs`・`workflow_gate_veil_mbt.rs`）が、同じ入力を判断の関数に渡してモデルの状態と照合します（種 `42`・32 本 × 最大 16 ステップ）。
- `crates/fraktory-tool-decision/tests/workflow.rs` は、例のテストと、モデルの不変条件と同じ性質の proptest です。
- `xtask/tests/workflow_triggers.rs` は、`ci.yml`・`main-pr-ci.yml`・他ワークフローの権限・ガードレール・ランナー選択・キャッシュ制限、および 3 分割モデルの不変条件重複・欠落検査を確かめます。
- `xtask/tests/ci.rs` は、移す前の `run:` のスクリプト（main の 444fa33）を GitHub Actions と同じ `bash --noprofile --norc -eo pipefail` で動かし、同じ入力で新しい命令と、標準出力、標準エラー、`$GITHUB_OUTPUT`、終了コードが一致することを確かめます。一時リポジトリで作ったテストマージ、`main` が進んだ後のテストマージ、親の逆のマージ、親が3つのマージと、base と head の組（350通り）、Lean の検査の変更判定のイベント、base、変更の組（100通り）、ゲートの結果の組（251通り）です。緑の CI では通らない失敗の側も含みます。`ci-checkout` の参照スクリプトには、マージキューの第 1 親検証と、`pull_request` のテストマージ検証（#108）で足した第 1 親鎖の確かめを書き足してあります。
- `xtask/tests/ci.rs` の `a_test_merge_onto_main_that_moved_after_the_event_base_passes` は、#108 を一時リポジトリで再現します。`main` がイベントの base から進んだ後に作ったテストマージが通ることを確かめます。`a_test_merge_onto_anything_but_main_at_or_after_the_event_base_fails` は負の対照で、head が違うもの、古い `main` に重ねたもの（逆行）、base から分かれた枝や無関係の枝に重ねたもの、base が第 2 親の側にしか無いもの、親が逆のもの、親が 0・1・3 個のものがどれも落ちることを確かめます。`a_test_merge_without_the_main_ref_fails_closed` は、`refs/remotes/origin/main` が無いと落ちることを確かめます。`formal_evidence_compares_a_test_merge_with_the_verified_first_parent` と `syn_check_guard_compares_a_test_merge_with_the_verified_first_parent` は #173 を再現します。`main` の前進分に本番の Rust や緩めた syn-check の規則があっても、`ci-checkout` が書いた第 1 親と比べれば通り、イベントの base と比べると落ちることを確かめます。

## security と週1回の検証の判断のテスト

`security.yml` と `verification-weekly.yml` の `run:` から移した判断は、`crates/fraktory-tool-decision` の `workflow::trivy` と `workflow::weekly` にあります（#86）。Trivy の結果を数えるかと ID ごとの件数、schedule で前回の run から main が進んだか、Veil のログから読む数と所要時間の分け方です。組み方は [tooling.md](tooling.md) の「移行の記録（security と週1回の検証）」にあります。次の3つで検査します。

- `models/tooling/security_weekly.qnt` は判断の参照モデルです。Veil のログの行は、種類（正しい行と、数の無い行や末尾の `.` の無い行のような形の崩れた行）と数の組で持ちます。`crates/fraktory-tool-decision/tests/security_weekly_mbt.rs` の `Driver` が、その組を本物の行の文字列に書き起こして判断の関数に渡し、Trivy の結果の判定と ID ごとの件数、前回の run を読んだかと理由と動かすか、読んだ3つの数とチェッカーの起動の行の有無、3つの所要時間をモデルの状態と照合します。種は `42` に固定し、32本の操作列を最大32ステップずつ生成します。結果の並びは、FAIL でない設定の誤りが1つだけの並びと、数える結果が1つだけの並びも、自由な並びと同じくらい選びます。自由に選ぶと、判断が1つを見落とす誤りを捕まえる組がほとんど選ばれないためです（#83 の記録）。
- `crates/fraktory-tool-decision/tests/security_weekly.rs` は、例のテストと、モデルの不変条件と同じ性質の proptest です。標準ライブラリで書いた参照と比べます。ログの数の読み方は、パターンの断片と数字と雑音をつないだログで、すべての位置から試した最後の一致と比べます。
- `xtask/tests/security_weekly.rs` は、移す前の3つの `run:`（main の 77b3c59）を GitHub Actions と同じ `bash --noprofile --norc -eo pipefail` で動かし、同じ入力で新しい命令と、標準出力、`$GITHUB_OUTPUT`、`$GITHUB_STEP_SUMMARY`、`gh` に渡した引数、終了コードを比べます。検出ありの Trivy の結果と、workflow_dispatch では通らない schedule の道（前回の run との比較）を含みます。前の段は jq を使うので、jq が無ければテストは失敗します。入力の一覧は [tooling.md](tooling.md) にあります。

## 不変条件の検査

### 値の規則

参照モデルには次の10個の不変条件があり、`valueRulesInvariant` はその論理積です。

- 対応が1対1であること（`shapeMappingIsBijective`）
- 名前が互いに異なること（`namesAreDistinct`）
- 開始と終了の handler が開始と終了の形からだけ来ること（`terminalHandlersComeFromTerminalShapes`）
- 総実行回数は最初の実行を含むこと（`totalAttemptsIncludeFirstRun`）と、2^32 以下であること（`totalAttemptsAtMostTwoPow32`）
- 単位の表が ms、s、m、h、d の関係に合うこと（`timeUnitsAreConsistent`）
- 解決した Timeout のミリ秒が 1 以上 u64::MAX 以下であること（`timeoutMillisFitInU64`）
- EdgeWeight の比較が全順序であること（`edgeOrderIsTotal`）と、大きいほど `Greater` になる向きであること（`edgeOrderIsAscending`）
- `type` 属性が空でなければ `shape` より `type` の値が優先され、空なら `shape` 由来の組み込み handler にフォールバックし、状態上の解決結果もその規則に従うこと（`nodeTypeOverridesShape`）

`quint verify` は Apalache を使って、指定した手数までのすべての実行でこの条件が成り立つことを確かめます。Apalache は初回に Quint が取得します。実行には Java が必要です。

```sh
mise run verify-model
```

必須の CI（`ci.yml` の `Quint models` ジョブ）では Apalache を `--max-steps 5` で実行します。また、`ci.yml` の必須ジョブ `Veil full-state check`（対象変更時および `push`・`workflow_dispatch`・base 不明時）と週1回の検査（`verification-weekly.yml`）では、`models/attractor/value_rules.qnt`（参照先の `models/attractor/types.qnt` を含む）の `valueRulesInvariant` を Veil のコンパイル済みモデル検査器（`cargo xtask veil-check` が呼ぶ `quint verify models/attractor/value_rules.qnt --backend veil --invariants valueRulesInvariant`、`#model_check compiled`）で到達する状態の範囲を残らずたどって検査します。これは標本の定数と到達状態の範囲の全状態検査（Veil）であり、Lean のカーネルが検査した証明ではありません（信頼の前提は Quint のパーサと型検査、Veil の取り込み、Veil のモデル検査器の実装、Lean のコンパイラと実行時）。

### 検査ゲートの判断

`models/tooling/gate.qnt` には次の4つの不変条件があり、`gateInvariant` はその論理積です。Lean の証明（`verification/lean/FraktoryVerification/Tooling/Gate.lean`）は、同じ名前の定理で同じ性質を Rust の判断の関数について示します。

- 対象のファイルが1つも無いゲートは、red なら RETRY、rust 以外のほかのゲートなら SKIPPED になり、SUCCESS にならないこと（`noTargetIsSkipped`）
- 検査が1つでも失敗したら、SUCCESS も PARTIAL_SUCCESS も返さないこと（`failedCheckNeverSucceeds`）。red ではテストが実装の前に通ることと、失敗が変更を指さないことを、mutants では終了コードが 0 でも 3 でもないことと、3 で見逃しがあることを失敗とみなします
- SUCCESS は、ゲートのすべての検査が通ったときだけ返すこと（`successNeedsEveryCheck`）
- 標準エラーに書く量の3倍に標準出力の語の長さを足しても、TAKT の上限の 65,536 バイトを超えないこと（`stderrWithinLimit`）。TAKT は出力を UTF-8 として読み、不正なバイトを3バイトの U+FFFD に置き換えて数えるためです

どの手も直前の状態を見ずに結果を決めるので、`gateInvariant` は帰納的です。`mise run verify-model` は、手数を区切った検査に加えて、変数の範囲と `gateInvariant` の論理積（`gateInductive`）を `quint verify --inductive-invariant` でも確かめます。

### 変異検査の判断

`models/tooling/mutate_model.qnt` には次の不変条件があり、`mutateModelInvariant` はその論理積です。Lean の証明（`verification/lean/FraktoryVerification/Tooling/MutateModel.lean`）が、どの不変条件をどの定理で示しているかは、そのファイルの冒頭の表にあります。

- 違反した不変条件の集合が宣言と一致しなければ、拒否できたと数えないこと（`rejectedNeedsSameInvariants`）。宣言の並びに同じ名前が2度あれば、一致しません
- MBT が失敗し、最初に食い違った action と項目が宣言と一致しなければ、拒否できたと数えないこと（`rejectedNeedsMbtMismatch`）
- 違反の集合と MBT の食い違いがどちらも宣言と一致すれば、拒否できたと数えること（`matchingMutantIsRejected`）
- 拒否できた変異の観測で、宣言を自己検査の対照に替えると、拒否できたと数えないこと（`controlsAreNotRejected`）
- 置き換えられるのは、空でない置き換え元がちょうど1か所に当たるときだけであること（`replacementHitsExactlyOnce`）
- pull_request 以外で起動したら全件を走らせること（`otherEventsAlwaysRun`）
- 比べられる base が無ければ走らせること（`noBaseRuns`）
- 各定義に関係する変更を見逃さず、共通の変更では両方の標本を選ぶこと（`requiredChangeRuns`、`relatedDefinitionsRun`）
- 飛ばすのは、関係するファイルが1つも変わっていないときだけであること（`skipNeedsNoRelevantChange`）
- pull_request で比べられる base があり、関係するファイルが変わっていなければ飛ばすこと（`unchangedPullRequestSkips`）

`gate.qnt` と同じく、どの手も直前の状態を見ずに互いに独立な変数を書くので、`mutateModelInvariant` は帰納的です。必須の CI（`mise run verify-model`）では、変数の範囲との論理積（`mutateModelInductive`）を `quint verify --inductive-invariant` で検査します（初期状態と任意の1手の遷移で `mutateModelInductive` が保たれることを確かめ、手数に関係なく到達可能なすべての状態で `mutateModelInvariant` が成り立つことを押さえます）。これはモデルに書いた有限の定数集合の範囲で Quint の変換・Apalache・SMT ソルバーを信頼した検査であり、Lean のカーネルが検査した証明ではありません（Rust 実装についての証明は `MutateModel.lean` で別途行います）。有界検査（`--max-steps 5`）はこの帰納的不変条件の検査に包含され、`decideChanges` の展開が各手で積み上がって Apalache の既定の Java ヒープ（4GB）を超えるため、週1回の検査（`verification-weekly.yml`）には置きません。

`models/tooling/mutate_model_shard.qnt` には次の2つの不変条件があり、`mutateModelShardInvariant` はその論理積です。Lean の証明は同じ `MutateModel.lean` にあります。

- 定義をシャードへ漏れなく割り当て、有効シャード数の範囲に収め、シャードの中では元のソート順を保つこと（`shardPartitionAndOrderValid`）
- 計画の成功、空でないシャード数、全シャードの成功の3つがそろったときに限り、ゲートを通すこと（`shardGateAntiSkip`）

どちらの手も直前の状態を読まず、2つの不変条件はそれぞれ片方の手が書く変数だけを見ます。1手で到達できる状態を全部確かめれば足りるので、CI では `--max-steps 1` で検査します。変異の判定とは状態も入力も共有しないため、`mutate_model.qnt` から独立させています（[aeneas-guide.md](aeneas-guide.md) の「大規模 `.qnt` の独立サブシステム分割パターン」）。2つのモデルが分割前の13件の不変条件を重複も漏れもなく分け持つことは、`xtask/tests/workflow_triggers.rs` の `mutate_model_split_models_partition_invariants_without_duplication` で確かめます。

### マージ工程の判断

`models/tooling/merge_pr.qnt` には次の14の不変条件があり、`mergePrInvariant` はその論理積です。Lean の証明（`verification/lean/FraktoryVerification/Tooling/MergePr.lean`）は、各定理の説明の `Quint:` の行が指す不変条件と同じ性質を、Rust の判断の関数について示します。

- SUCCESS か PARTIAL_SUCCESS を返すのは、マージの前の条件がすべて通ったときだけ（`successNeedsEveryCheck`）。SUCCESS は、`--dry-run` か、マージを確かめたときだけ（`successNeedsMergeOrDryRun`）
- Fraktory CI Gate が成功しなければマージもキューへの投入も求めない（`mergeNeedsCiGate`）
- CodeRabbit を飛ばす経路も含めて、進む（マージ、キューへの投入、飛ばすコメントのどれかを求めるか、SUCCESS か PARTIAL_SUCCESS を返す）のは、Fraktory CI Gate が成功し、Codex が HEAD のレビューを終え、未解決のスレッドが 0 件で、スレッドが 100 件以下のときだけ（`mergeNeedsGateCodexAndThreads`）
- Codex が HEAD のレビューを終えていなければ、どれだけ待っても進まない（`mergeNeedsCodexOnHead`）
- CodeRabbit のレビューが終わっていなければ、3つの経過秒のうちあるものがどれも 900 秒以上のときだけ進む（`mergeNeedsCodeRabbitOrWait`）
- CodeRabbit を飛ばしてマージに進むのは、それを PR に残せたときだけ（`skippedCodeRabbitNeedsComment`）
- CodeRabbit を飛ばすコメントを求めるのは、CodeRabbit のレビューが終わっておらず、ほかのマージの前の条件がすべて通り、`--dry-run` でないときだけ（`skipCommentNeedsEveryCheck`）
- Fraktory CI Gate まで通っても、Codex のレビューか CodeRabbit の待ち時間が終わっていなければ RETRY（`unfinishedReviewRetries`）
- 未解決のスレッドが1件でもあれば、マージもキューへの投入も求めず、SUCCESS も PARTIAL_SUCCESS も返さない（`unresolvedThreadNeverMerges`）
- マージかキューへの投入を求めたなら、固定する HEAD は読んだ PR の HEAD と等しい（`pinnedHeadIsReadHead`）
- マージの前の条件を通り、マージの最後の観測が PR はキューにあると言うなら、PARTIAL_SUCCESS を返す（`queuedIsPartialSuccess`）
- base にマージキューが無いと読めたときだけ `gh pr merge` を使う（`mergeQueueNeverAutoMerges`）
- 求めるのはまだ観測していないものだけで、観測の種類の数（10）を超えない（`observationLoopStops`）

キューに入ったかと、`gh pr merge` を使ったかの2つの不変条件は、判断の道筋ではなく選んだ答えから決めます。判断を崩す変異が、不変条件の側まで巻き込まないようにするためです。レビューと待ち時間の条件も、同じ理由で `decision` とは別の式で書きます（`decision` はいちばん短い経過秒を 900 と比べ、不変条件は3つをそれぞれ 900 と比べます）。`runMerge` は直前の状態を参照せず、毎回すべての観測結果を選び直します。CI では `--max-steps 5` で検査します。

### workflow の判断

workflow 系の全 46 不変条件は、Apalache の SMT 負荷を削減するために独立した 3 つの単一正本モデルへ重複なく分割しています（Issue #162 で 4 分割し、Issue #210 で旧 `workflow.qnt` の 14 不変条件を、Issue #199 で日次の Issue 管理の 5 不変条件を廃止。`xtask/tests/workflow_triggers.rs` の `workflow_split_models_partition_invariants_without_duplication` で 46 件の重複なし・欠落なしを検証します）。不変条件と定理の対応は、`verification/lean/FraktoryVerification/Tooling/Workflow.lean` 冒頭の表と、`Workflow.lean` と `Queue.lean` の各定理の `Quint:` 行にあります。

- `models/tooling/workflow_ops.qnt`（`workflowOpsInvariant`・13 不変条件）: マージキューの PR 番号・コミット区間、ジョブの結果の読み取り、`merge-group-sweep`、`ignored-tests`
- `models/tooling/workflow_ci.qnt`（`workflowCiInvariant`・25 不変条件）: CI checkout（`pull_request` のテストマージ検証と `merge_group` 第 1 親検証を含む）、`lean_changes`、Wave 6 concurrency 分離・`syn-check-guard`・80% 時間枠マージン
- `models/tooling/workflow_gate_veil.qnt`（`workflowGateVeilInvariant`・8 不変条件）: `veil_changes`（標本の定数と到達状態の範囲の全状態検査である Veil の変更判定）・`Fraktory CI Gate`・`ci.yml` ジョブ実行条件（`models/tooling/workflow.mutants.json` の対象）

`resolveMergeGroup` は PR を最大 2 件、直線履歴を最大 4 コミットに絞り、イベントの base と末尾、ref の PR 番号、キューの一覧を入力とします。MBT は `merge_group_entries` の返した項目の番号、両端、元のコミット数を順に比較します。

- `queueCoversHistoryOnce` は、履歴の各コミットがちょうど 1 項目の区間に入ることを確かめます。
- `queuePreservesOrderAndRef` は、返した項目が入力の一覧の連続した部分と同じ順で、末尾の番号が ref と一致することを確かめます。
- `validQueueResolves` は、単独、2 件、先行の項目が base にある場合、先行の項目が一覧から消えた場合に結果を返すことを確かめます。

最初の 2 条件は、一覧と履歴の長さを制限せず、`Queue.lean` の同名の定理で証明します。Lean ではさらに、各項目の base と head を結ぶ履歴の区間が、一覧の順に位置 0 から履歴の末尾まで隙間なくつながることを示します。隣り合う区間は境界を共有し、重複がないことも同じ区間について示します。3 番目は Quint と MBT、Rust の試験で確かめます。複数の親や GitHub の null 応答は Rust の試験で扱います。

- CI の checkout を PR のテストマージと認めるのは、head と第 1 親が空でなく、親がちょうど第 1 親、head の順のときだけ（`testMergeNeedsActualBaseThenHead`）。第 1 親はイベントの base と同じでなくてよいが（`main` が進んだ直後はイベントの base が古い。#108）、base が空でなく、第 1 親から始まる第 1 親鎖に含まれ（`testMergeNeedsEventBaseInFirstParentChain`）、第 1 親が `main` の第 1 親鎖に含まれなければならない（`testMergeNeedsActualBaseOnMain`）。これらがそろえば認める（`matchingTestMergePasses`）。モデルの手 `checkCheckout` は値を別々に引くので、認める組にはほとんど当たらない。手 `checkTestMerge` は、第 1 親を第 1 親鎖の先頭にし、見出しの最初の親もそれに合わせて引くので、`main` が進んだ直後に認める組と、head の違い、逆行、base から分かれた枝で認めない組に当たる。`outputs.base` に書くのは、`main` への PR では `test_merge` が確かめた第 1 親だけで（`writtenBaseIntoMainIsVerifiedFirstParent`）、確かめたときは必ず書く（`verifiedTestMergeWritesItsFirstParent`）。ほかの枝への PR ではイベントの base を書く（`otherBranchWritesEventBase`、#173）。マージキューの checkout を認めるのは、head が空でなく checkout が head と同じときだけ（`groupHeadNeedsSameCommit`）
- 比べられる base が無ければ Lean の検査を走らせ（`leanNoBaseRuns`）、pull_request、merge_group、push のほかのイベントでも走らせる（`leanOtherEventsRun`）。飛ばすのは、関係するファイルが1つも変わっていないときだけで（`leanSkipNeedsNoRelevantChange`）、比べられる base があり関係するファイルが変わっていなければ飛ばす（`leanUnchangedSkips`）
- `Fraktory CI Gate` を通すのは、`ci`・`check`・`quint`・`veil`・`aislop`・`lean` の 6 つがどれも `success` で、かつ `qnt-mutants-result` が `success` か（`pull_request`・`merge_group` の双方で）空文字のときだけ（`gatePassesOnlyWhenAllSucceed`）。マージキューの ref から番号を読めるのは決まった形の ref だけで（`queueNumberNeedsQueueRef`）、ジョブの結果を成功と読むのはちょうど `success` のときだけ（`statusSuccessOnlyOnSuccess`）

どの手も直前の状態を見ずに結果を決め、手ごとに別の変数を書くので、1手で到達できる状態を全部確かめれば、到達できるすべての状態を確かめたことになります。必須の CI（`mise run verify-model` が呼ぶ `cargo xtask verify-model`）では 3 モデルそれぞれを `quint verify --max-steps 1` で検査します（手元で 3 モデル合計約 15 秒: `workflow_ci.qnt` 約 6.2 秒、`workflow_ops.qnt` 約 4.7 秒、`workflow_gate_veil.qnt` 約 4.1 秒）。

### security と週1回の検証の判断

`models/tooling/security_weekly.qnt`（blob SHA `6fcb72ef101a3e77d537adc34c7dfc4c609bf5ee`）には次の16の不変条件があり、`securityWeeklyInvariant` はその論理積です。Lean のカーネルが確かめた証明（`verification/lean/FraktoryVerification/Tooling/SecurityWeekly.lean`）が、どの不変条件をどの定理で示しているかは、そのファイルの冒頭の表にあります。

- Trivy のレポートが無いか空なら、MissingReport で失敗にし、件数を出さない（`trivyMissingReportFails`）。レポートがあれば、数える結果があるときだけ Found（失敗）にし（`trivyFoundIffCounted`）、無ければ Clean にする（`trivyCleanWithoutCounted`）。ID ごとの件数は、その ID の数える結果の数（`trivyCountsAreCountedFindings`）。設定の誤りを数えるのは Status がちょうど `FAIL` のときだけで、脆弱性と秘密は Status に関係なく数える（`trivyMisconfigurationNeedsFail`）。失敗にするのは、件数の表に1行以上あるときだけ（`trivyFoundIffTableHasRows`）
- schedule でなければ、前回の run を読まずに動かす（`changesOtherEventsRun`）。schedule なら前回の run の head を読み（`changesScheduleAsksPrevious`）、今の main と同じなら動かさず（`changesSameHeadSkips`）、違えば動かす（`changesMovedRuns`）。前回の run が無い（空）も違うとみなす。動かさないのは、schedule で前回の head と今の main が同じときだけ（`changesSkipNeedsSameHead`）
- Veil のログから読む数は、その項目を読ませる行のうち最後の行の数で、そういう行が無ければ読まない（`veilReadsTheLastNumber`）。形の崩れた行からは読まない（`veilIgnoresMalformedLines`）。合計は終了から開始を引いた秒で、時計が戻れば負になる（`veilTotalIsEndMinusStart`）。チェッカーの起動の行が無ければ、構築と探索の時間は分からない（`veilNoMarkerUnknown`）。起動の行があれば、2つの和が合計になる（`veilSplitSumsToTotal`）

どの手も直前の状態を見ずに結果を決め、手ごとに別の変数を書くので、`workflow_ops.qnt` などと同じく、1手で到達できる状態を全部確かめれば足ります。必須の CI（`cargo xtask verify-model`）では `quint verify --max-steps 1 --invariant securityWeeklyInvariant` で検査します（手元で Apalache が約5秒）。

### ローカル形式検証ゲートの判断

`models/tooling/local_gate.qnt` は、本番 Rust のパス判定（`local_gate::plan`）、Apalache の並列数（`local_gate::mode`）、`Lean 対象外` の厳格 4 類と証拠判定（`local_gate::evidence`）、Lean の公理監査（`local_gate::lean_audit`）の参照モデルです。10 の不変条件の論理積 `localGateInvariant` を `cargo xtask verify-model` の `--max-steps 1` で Apalache 検査し、`crates/fraktory-tool-decision/tests/local_gate_mbt.rs` で Quint Connect による MBT（`local_gate_matches_model`）を、`xtask/tests/local_gate.rs` で負の対照（検証の証拠がない本番 Rust の変更、`Lean 対象外` 不正宣言と `aeneas-unsupported` 自己申告拒否、`val invariant` 予約語衝突）を検査します。Lean の証明は `verification/lean/FraktoryVerification/Tooling/LocalGate.lean` にあります。

なお、Quint 0.35.0 の Veil `--proofs` で構文衝突を起こす `val invariant` 宣言は、`cargo xtask check-qnt-reserved` および `cargo xtask verify-model` で機械的に拒否します。

### そのほかのツールの判断（`bug_pr_mbt`・`req_trace`・`quint_lean`）

Wave 4 以降および Issue #112 で追加した 3 つの判断モジュールも、同じ 3 層（Quint 参照モデル・MBT/PBT・Lean 証明）で検査します。いずれも各手が直前の状態を読まないため、`cargo xtask verify-model` では `--max-steps 1` で Apalache 検査します。

- `models/tooling/bug_pr_mbt.qnt`（`bugPrMbtInvariant`、8 つの不変条件）: バグ修正 PR のトリアージと shift-left 証跡判定（`crates/fraktory-tool-decision/tests/bug_pr_mbt_mbt.rs`・`bug_pr_mbt.rs`、`verification/lean/FraktoryVerification/Tooling/BugPrMbt.lean`）。
- `models/tooling/req_trace.qnt`（`reqTraceInvariant`、12 の不変条件）: 要求トレーサビリティのタグ配置・カバレッジ・仕様節照合と実行可能テスト判定（`crates/fraktory-tool-decision/tests/req_trace_mbt.rs`・`req_trace.rs`、`verification/lean/FraktoryVerification/Tooling/ReqTrace.lean`）。
- `models/tooling/quint_lean.qnt`（`quintLeanInvariant`、8 つの不変条件）: Quint から Lean への翻訳モード判定・構文制約・ITF 記録検査（`crates/fraktory-tool-decision/tests/quint_lean_mbt.rs`・`quint_lean.rs`、`verification/lean/FraktoryVerification/Tooling/QuintLean.lean`）。

### Quint のモデルの検査を選ぶ判断（`quint_changes`）

`models/tooling/quint_changes.qnt` は、CI がどのモデルを Apalache で検査するかを選ぶ判断（`workflow::quint_changes`）の参照モデルです（#252）。モデルは4件、変更と `import` はその範囲の集合に絞ります。任意の数は `verification/lean/FraktoryVerification/Tooling/QuintChanges.lean` の同名の定理で証明します。`quintChangesInvariant` は次の11の不変条件の論理積です。

- 次のどれかに当たれば、すべての検査を流す
  - `pull_request` と `merge_group` のほかのイベント（`otherEventsRunAll`）
  - base が空か `0` だけか、コミットでない（`noBaseRunsAll`）
  - 変更の一覧を読めない（`unknownChangesRunAll`）
  - 検査そのものが依存するファイルが変わった（`infrastructureRunsAll`）
  - 検査が届かない `.qnt` が変わった（`unknownModelRunsAll`）
  - `import` を読めないか、循環している（`unknownImportsRunAll`）
- どれにも当たらなければ、検査を絞る（`narrowsOtherwise`）
- 変わったモデル（`changedModelsSelected`）と、選ばれたモデルを `import` するモデル（`importersSelected`）を選び、ほかは選ばない（`selectsOnlyDependents`）。変わったモデルがなければ1つも選ばない（`noModelChangeSelectsNone`）

手は、比べられる base がない（`decideIncomparable`）、base はあるが異常が1つ以上ある（`decideComparable`）、異常がない（`selectModels`）の3つに分け、入力が重ならないようにしています。どのトレースから読んでも、変異の食い違いが同じ手に最初に現れるようにするためです。どの手も直前の状態を読まないので、`--max-steps 1` で足ります。Lean では、選ばれるモデルが `import` の反射推移閉包とちょうど一致することと、単調性、冪等性も証明します。パスの分類は文字列の規則なので Quint では表さず、例のテストと proptest（`crates/fraktory-tool-decision/tests/quint_changes.rs`）で守ります。Lean では、分類が panic しないことと、`.qnt` を「関係がない」に分類しないことを証明します。git と実際の `models/` からの読み取り、`ci.yml` の配線は `xtask/tests/quint_changes.rs` が確かめます。

### main の失敗を Issue にする判断（`main_failure_issue`）

`models/tooling/main_failure_issue.qnt` は、`main` の push か定期実行で終わったジョブ1件（同じ試行の同じ名前のジョブに失敗か時間切れがあるかを含む）と Issue の一覧から、することを1つ選ぶ判断（`decide`）、Issue に記録したすべての失敗がなくなったかの判断（`all_failures_recovered`）、workflow の一覧の検査（`validate_workflow_registry`）の参照モデルです（#199）。Issue、1件の Issue に記録した失敗、workflow の一覧は、どれも2件までに絞ります。任意の長さは `verification/lean/FraktoryVerification/Tooling/MainFailureIssue.lean` の同名の定理で証明します。`mainFailureIssueInvariant` は次の10の不変条件の論理積です。

- 記録のない失敗か時間切れは、開いた自動の Issue がないときに限り新しい Issue にし（`createsOnlyWithoutOpenIssue`）、あるときに限り追記する（`commentsOnOpenIssue`）。どちらも、同じ実行を記録した自動の Issue があれば、閉じていても何もしない
- 追記と終了の相手は、同じジョブの、開いた、自動で作った Issue だけ（`touchesOnlyOpenAutomatedIssue`）
- 閉じるのは、同じ試行の同じ名前のジョブに失敗も時間切れもなく、Issue に記録したすべての失敗がなくなったことを示す成功だけ（`closesOnlyRecovered`）。そのような成功で、閉じてよい Issue があれば必ず閉じる（`recoveryCloses`）
- 同じ試行の同じ名前のジョブに失敗か時間切れがあれば、成功では何もしない（`sameAttemptFailureBlocksRecovery`）
- 失敗がなくなったと扱うのは、失敗より新しいコミットの成功か、同じコミットの、失敗より後に終わった成功だけ。古いコミット、系統の分かれたコミット、同じコミットで失敗と同じ時刻かそれより前に終わった成功では、なくなったと扱わない。すべての失敗がなくなったと扱うのは、記録した失敗が1件以上あり、そのどれもがなくなったときに限る（`aggregatedRecoversIffAllRecover`）
- 飛ばされたジョブ、取り消されたジョブ、`main` の push と定期実行のほかでは何もしない（`ignoredRunsDoNothing`）
- workflow の一覧を受け入れるのは、どのファイルも、見る一覧に1回か、理由つきで見ない一覧に1回だけあるときだけ（`registryAcceptsOnlyClassified`）。拒否の種類は、指したファイルの不備と一致する（`registryNamesTheFault`）

どの手も直前の状態を読まないので、`--max-steps 1` で足ります。固定の種の MBT では、Issue を閉じる場面がまれにならないように、ジョブの手（`decideIssue`）の半分を、`main` の成功と閉じる相手になる Issue に絞ります。同じ名前の失敗の有無は絞らないので、閉じる場面と閉じない場面の両方が現れます。例のテストと proptest は `crates/fraktory-tool-decision/tests/main_failure_issue.rs` にあります。GitHub からの観測（自動で作った印、ジョブの対応、実行の記録、記録した失敗ごとのコミットの前後と完了の時刻の前後、`cancelled` のジョブが時間切れか取り消しかの読み分け、同じ試行の同じ名前のジョブに失敗か時間切れがあるか）は `xtask` にあり、モデルと証明の対象ではありません。

1回の実行（`records_run`）は、run の id とジョブの完了の時刻（`completed_at`）で見分ける前提です。一部のジョブだけを再実行すると、流し直していないジョブも、新しい `run_attempt` と元の `completed_at` で届くためです。

`xtask/tests/main_failure_issue/main.rs` が `cargo xtask main-failure-issue` を試します。`check-registry` は、実際の一覧が通ることと、壊した一覧、読めない `name:`、購読先のずれを原因ごとに拒否することを確かめます。`sync` と `verify` は `gh` のスタブで流し（`main_failure_issue/sync.rs`）、GitHub に送る書き込みと終了コードを見ます。偽の印、2ページ目の記録、逆順や分岐した失敗、再送、終了だけの失敗、壊れた応答を含みます。`cancelled` のジョブは、実際の注釈の形で、時間切れ、concurrency と手動の取り消し、ステップのない取り消し、理由の分からないものに分かれることと、ほかのジョブの注釈を読まないことを確かめます。同じ試行に同じ名前のジョブが複数あるときは、失敗、時間切れ、時間切れか理由の分からない `cancelled` のどれでも、成功との並び順によらず Issue を閉じないことと、別の名前の失敗や手動の取り消しでは閉じることを確かめます。`main-failure-issue.yml` の権限、起動の条件、固定した checkout は、壊した版を拒否することも確かめます。完了の時刻の読み取りは `xtask/src/main_failure_issue/timestamp_test.rs` にあります。

`xtask/tests/requirements_trace_daily.rs` は、`cargo xtask requirements-trace-daily` が `mise` のスタブで2つの検査を必ず両方流し、両方が成功したときだけ 0 で終わり、`gh` を一度も呼ばないことを確かめます。`issues: write` を持つワークフローが `main-failure-issue.yml` だけであることも確かめます。

### パッケージの中のファイルの役割の判断（`package_cohesion`）

`models/tooling/package_cohesion.qnt` は、追跡しているパスを、入口、単体テスト、親、末端、対象外の5つに分ける判断（`package_cohesion::classify`）の参照モデルです（#285）。パスを、ルート、ディレクトリの列、拡張子を除いた名前、拡張子で表します。`packageCohesionInvariant` は次の10の不変条件の論理積です。

- どのパスにも、ちょうど1つの役割が付く（`everyPathHasOneRole`）
- 対象は、`crates`、`tools`、`xtask` のどれかの、`src` という名前のディレクトリの下の `.rs` だけ（`outsideIffNotRustUnderSrc`）。`src` より上のディレクトリの数は問わない（`depthDoesNotMatter`）
- 入口は `src` の直下の `lib.rs` と `main.rs` だけ（`entryIffDirectlyUnderSrc`）、単体テストは `_test.rs` で終わるものだけ（`unitTestIffTestSuffix`）
- 親は、残りのうち、同じ名前のディレクトリに追跡しているパスがあるものだけ（`parentIffSameNamedDirectory`）。中のファイルは `.rs` でなくてもよい。ほかは末端で、`mod.rs`、`tests.rs`、`*_tests.rs` も除外しない（`testsAndModAreNotExcluded`）
- パスか、`src` の下の `.rs` が無いルートがあれば、空の一覧ではなくエラーを返し（`gapIsNeverAnEmptyResult`）、そのルートを正しく名指す（`gapNamesTheFault`）。無ければ必ず役割を返す（`completeRootsAreClassified`）

どの手も直前の状態を読まないので、`--max-steps 1` で足ります。手は、`src` の下の `.rs`（`classifySource`）、対象外のパス（`classifyOutside`）、ルートの欠け（`reportGap`）の3つに分け、5つの役割と2種類のエラーのどれも、乱数の再生でまれにならないようにしています。MBT の driver は、手が選んだパスの役割とエラーの出現回数を、`--nocapture` のときに出します。バイト列での区切りの扱い（`foo.rs` と `foobar/a.rs`、`src2/`、`my_src/` など）は、例のテストと proptest（`crates/fraktory-tool-decision/tests/package_cohesion.rs`）と、任意の長さの一覧についての Lean の証明（`verification/lean/FraktoryVerification/Tooling/PackageCohesion.lean`）で守ります。

### ディレクトリの直下の末端と、接頭辞を共有するファイルの上限（`package_cohesion_limits`）

`models/tooling/package_cohesion_limits.qnt` は、末端を 20 件より多く直下に置くディレクトリと、その中の 5 件より多いファイルが共有する接頭辞を挙げる判断（`package_cohesion::find_violations`）の参照モデルです（#285）。役割は与えられたものとして扱い、分け方は `package_cohesion.qnt` に任せます。`packageCohesionLimitsInvariant` は次の 4 つの不変条件の論理積です。

- 違反の所属は、そのディレクトリの直下の末端の全部で、子ディレクトリの末端も末端でないものも入らない。件数は所属の数と一致する（`directLeavesExact`）
- 違反になるのは、直下の末端が 21 件以上のディレクトリの全部で、どれも 1 回だけ現れる（`directoryLimitExact`）
- 接頭辞の違反の所属は、接頭辞と `_` の後に続きがある末端と、接頭辞そのものが名前の末端か親の全部で、入口、単体テスト、似た名前、別のディレクトリのファイルは入らない。件数は所属の数と一致し、末端の頭を 2 度数えない（`prefixMembersExact`）
- 接頭辞の違反になるのは、共有するファイルが 6 件以上の接頭辞の全部で、どれも 1 回だけ現れる（`prefixLimitExact`）

どの手も直前の状態を読まないので、`--max-steps 1` で足ります。手は、直下の上限の前後を数える `countLeaves`、子ディレクトリの末端を混ぜる `countBesideChild`、接頭辞の上限の前後を数える `countPrefix` の 3 つです。モデルはファイルを 1 件ずつではなく、ディレクトリ、役割、名前の形（`foo_*` など）ごとの件数で持ちます。MBT の driver は件数の分だけ本物のパスを組み立て、`classify` の付けた役割と `find_violations` の返した違反を、件数に戻してモデルと照合します。手ごとの合格と超過の回数は、`--nocapture` のときに出します。超過は、ディレクトリだけ、接頭辞だけ、両方の 3 つに分けます。入力の順序によらないこと、1 件ずつの所属、名前の端の `_` と連続した `_` の扱いは、例のテストと proptest（`crates/fraktory-tool-decision/tests/package_cohesion.rs`）と、前提 `Fits`（全パスのバイト長に 1 ずつ足した総和が `usize` に収まる）を満たすすべての一覧についての Lean の証明（`verification/lean/FraktoryVerification/Tooling/PackageCohesionLimits.lean`）で守ります。

### コミットの文の判断（`commit_message`）

文字列の構文の規則なので Quint のモデルは持たず、例のテストと proptest（`crates/fraktory-tool-decision/tests/commit_message.rs`）と Lean の証明（`verification/lean/FraktoryVerification/Tooling/CommitMessage.lean`）で守ります。

| 性質 | proptest | Lean |
| --- | --- | --- |
| 日本語の文字（U+2E80〜U+FFFF と U+20000 以上）が1つでもあるときだけ見つける | `japanese_matches_the_code_points`、`one_character_is_enough` | `has_japanese_iff` |
| 使ってよい型は一覧のものだけ | `the_type_list_is_closed` | `is_commit_type_iff` |
| 共著と AI の署名は、一覧の語句がどこにあっても見つける | `attribution_fails_wherever_it_is` | `has_ai_signature_iff`、`attribution_fault_spec` |
| 通った件名は、署名も日本語も無い Conventional Commits の形である | `an_accepted_subject_starts_with_a_listed_type` | `accepted_subject` |
| 形の合う件名は通る | `every_well_formed_subject_passes` | なし |
| 本文の行は、署名が無く、日本語が無いか有効な `Lean 対象外:` の宣言のときだけ通る | `a_declaration_passes_only_with_a_listed_category` | `body_accepted_iff` |
| `commit-msg` の verbose 差分除外（`checked_message_len`）は任意バイト列でパニックせず `0 ≤ r ≤ len` を返し、抽出パーサが一致する scissors＋差分を認めない入力では切り捨てず、1 行目 scissors＋直後差分では開始位置を返す（Lean の否定前提 `HasScissorsLine` / `HasVerboseDiffAfterScissors` は任意バイト位置からの開始を含み、差分妥当性は抽出パーサの成功で定義する） | `checked_message_len_stays_in_bounds_and_at_line_boundary`、`checked_message_len_never_truncates_without_scissors`、`checked_message_len_never_truncates_comment_only_tail`、`checked_message_len_strips_valid_verbose_diff_at_header_start` | `checked_message_len_bounds`、`checked_message_len_fail_closed`、`checked_message_len_no_scissors`、`checked_message_len_truncates_at_first_line`、`witness_plain_message_no_scissors`、`witness_verbose_diff_truncated` |

フックと CI の命令は、`xtask/tests/commit_message.rs` が一時的なリポジトリで確かめます。

### 手元のホームのパスの判断（`home_path`）

文字列の構文の規則なので Quint のモデルは持たず、例のテストと proptest（`crates/fraktory-tool-decision/tests/home_path.rs`）と Lean の証明（`verification/lean/FraktoryVerification/Tooling/HomePath.lean`）で守ります。

| 性質 | proptest | Lean |
| --- | --- | --- |
| 一覧に無い名前のホームのパスがあるときだけ見つける（健全性と完全性） | `the_decision_matches_the_reference_rule` | `exposes_home_iff` |
| 3種類の OS のパスは、一覧に無い名前なら必ず見つける | `every_private_name_is_found_on_every_os` | `macos_home_is_found`、`linux_home_is_found`、`windows_home_is_found` |
| 許可した名前だけの行は通る | `lines_with_only_allowed_names_pass` | `allowed_names_pass` |
| 許可した名前は一覧のものだけ | `a_longer_name_is_not_allowed` | `is_allowed_name_iff` |
| どのバイト列でも panic しない | `any_bytes_return` | `exposes_home_iff` |

命令と出力は、`xtask/tests/local_paths.rs` が一時的なリポジトリで確かめます。

## モデルの変異検査

`mise run mutate-model` は `cargo xtask mutate-model --all` を呼び、`models/` 配下のすべての `*.mutants.json` を探します。変異を参照モデルの写しに1つずつ当て、モデル検査と照合のテストで捕まえられるかを確かめます。定義を1件も検出できなければ失敗します。

- `models/attractor/dot.mutants.json`
- `models/attractor/graph.mutants.json`
- `models/attractor/value_rules.mutants.json`
- `models/tooling/gate.mutants.json`
- `models/tooling/local_gate.mutants.json`
- `models/tooling/mutate_model.mutants.json`
- `models/tooling/mutate_model_shard.mutants.json`
- `models/tooling/mutate_model_trace_order.mutants.json`
- `models/tooling/workflow.mutants.json`
- `models/tooling/workflow_ops.mutants.json`
- `models/tooling/quint_changes.mutants.json`
- `models/tooling/bug_pr_mbt.mutants.json`
- `models/tooling/main_failure_issue.mutants.json`
- `models/tooling/merge_pr.mutants.json`
- `models/tooling/req_trace.mutants.json`
- `models/tooling/quint_lean.mutants.json`
- `models/tooling/license_permits.mutants.json`
- `models/tooling/license_check.mutants.json`
- `models/tooling/license_definition.mutants.json`
- `models/tooling/package_cohesion.mutants.json`
- `models/tooling/package_cohesion_limits.mutants.json`

各定義にはモデルの `spec`、MBT の `test`、検査するコードのパスの配列 `targets` を書きます。MBT のパスは `crates/<package>/tests/<test>.rs` です。`targets` にはリポジトリのルートからの相対パスで、モジュールの入口と配下のディレクトリを指定します。モデルの import 先、別のモジュールを経由して使うコードも `targets` に含めます。空の配列や存在しない場所はエラーです。変更の判定と定義の検査も、全件実行と同じ方法で定義を探して読みます。

`scripts/mutate-model-changes.sh` は `pull_request` イベントで呼ぶと base からの差分が定義自身・`spec`・MBT・`targets` に当たる定義を選びますが、現行の `ci.yml` では `qnt-mutants-plan`・`qnt-mutants`・`qnt-mutants-gate` を `pull_request`・`merge_group` で起動しません。そのため、PR・`merge_group` では、`Quint models` ジョブ内で全定義の整合・型検査（`mise run check-mutant-definitions`、`cargo xtask mutate-model --check-definitions`）を毎回動かすのに加え、`Rust checks` ジョブ内で変更対象の定義に対する `cargo xtask check-mutant-trace-order --changes` を実行します。

定義の `package` は照合のテストを持つ crate で、省略すると `fraktory-domain` です。Apalache を伴う実際の変異実行は、`push: main` および手動 `workflow_dispatch`（`jobs=all` または `jobs=qnt-mutants`）で `qnt-mutants-plan` が `models/**/*.mutants.json` を重み付き LPT で動的分割（既定 4 シャード、`vars.QUINT_MUTATION_SHARDS` で調整可能）し、`qnt-mutants` マトリクスが `apalache` キャッシュ（Quint 固定バージョン鍵）付きで各シャードを並列実行、最後に `qnt-mutants-gate`（`cargo xtask mutate-model-gate`）が計画成功・非空シャード数・全シャード成功を検証します。各シャードの割当と実行した定義ごとの秒数はジョブのログに出ます。

共通の道具は `crates/fraktory-tool-decision/src/mutate_model/changes/relevant.rs` の `common` に列挙しています。

週1回の検査（`verification-weekly.yml` の `schedule`）では、まず `changes` ジョブが実行され、前回の定期実行から `main` が進んでいない場合は `mutations-plan`・`mutations` ジョブ（および各検査ジョブ）がスキップされます。`main` が進んでいるときは `mutations-plan` の動的シャード計画に従い `mutations` マトリクスで全件の変異検査を Apalache キャッシュなしで実行します。判定は `mise run test-mutate-model-changes` で確かめられます。

```sh
mise run mutate-model
```

- 変異は、写しの `.qnt` の文字列を1か所だけ置き換えて作ります。置き換え前の文字列がちょうど1か所に当たらない定義は誤りとして失敗します。写しは OS の一時ディレクトリに作り、終わったら消します。
- 変異を拒否できたと数えるのは、違反した不変条件の集合が宣言と完全に一致し、照合のテストが宣言した action と項目で最初に食い違ったときだけです。項目は状態のフィールド名か、driver の変換の失敗を表す `parse` です。別の理由で落ちた変異は拒否に数えません。
- 変異の前に、固定の種で生成した操作列にすべての action が1回以上出ることを確かめます。
- 判定器が「落ちれば拒否」に退化していないことを、宣言を替えた対照で毎回確かめます。
- 判定は `crates/fraktory-tool-decision` の `mutate_model` にあり、quint と cargo を写しで動かす部分は `xtask/src/mutate_model.rs` にあります（#73 で `scripts/mutate-model.mjs` から移しました）。

詳細は [Quint Connect の公式ドキュメント](https://docs.rs/quint-connect/0.1.2/quint_connect/)を参照してください。

## Lean による形式検証

Charon と Aeneas で Rust のコードを Lean に変換し、Lean で証明を検査する手順は [lean-verification.md](lean-verification.md) にまとめています。
