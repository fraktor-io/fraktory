# Aeneas と Lean による形式検証

Rust のコードを [Charon](https://github.com/AeneasVerif/charon) と [Aeneas](https://github.com/AeneasVerif/aeneas) で Lean に変換し、変換結果について Lean で証明を書いて検査します。Quint Connect によるモデルベーステスト（[testing.md](testing.md)）が実行例をモデルと照合するのに対し、こちらはすべての入力について性質が成り立つことを示します。

証明の書き方、Aeneas に合う Rust の書き方の約束、コマンドの流し方は [aeneas-guide.md](aeneas-guide.md) にまとめています。

## 検証対象

検証対象は `crates/fraktory-domain`、`crates/fraktory-dot`、`crates/fraktory-tool-decision` のライブラリの本体です。Charon の `--start-from` で、証明の対象の関数と、そこから辿れるものだけを変換します（`scripts/verify-lean.sh` の `domain_start_from`、`dot_start_from`、`tool_decision_start_from`）。

`crates/fraktory-domain` で変換するのは次の関数です。

- `attractor::max_retries::MaxRetries::total_attempts`
- `attractor::stage::timeout::Timeout::parse_millis_bytes`、`TimeUnit::parse_bytes`、`TimeUnit::millis`、`TimeUnit::millis_of`、`TimeUnit::largest_dividing`（`Timeout` の `"amount + unit"` バイト列解析・単位解析・単位換算・桁あふれ／ゼロ拒否・最大割切単位選択。中で呼ぶ `attractor::bytes::equal`・`attractor::decimal::leading_digit_count`・`attractor::decimal::decimal_value` も辿られる）
- `attractor::edge_weight::EdgeWeight` の `Ord` の実装（上位の trait の `PartialOrd` と `PartialEq` も辿られる）
- `attractor::node_id::check_identifier`（識別子の規則の検査）と `NodeId::parse`
- `attractor::shape::Shape::handler_type`（形から組み込み handler への対応）、`Shape::parse_bytes` と `Shape::as_bytes`（形の名前のバイト列解析・正規バイト列変換。中で呼ぶ `attractor::bytes::equal` も辿られる）
- `attractor::context::fidelity_mode::FidelityMode::parse_bytes` と `FidelityMode::as_bytes`（忠実度モードのバイト列解析・正規バイト列変換。中で呼ぶ `attractor::bytes::equal` も辿られる）
- `attractor::context::reasoning_effort::ReasoningEffort::parse_bytes` と `ReasoningEffort::as_bytes`（推論強度のバイト列解析・正規バイト列変換。中で呼ぶ `attractor::bytes::equal` も辿られる）
- `attractor::stage::stage_status::StageStatus::parse_bytes` と `StageStatus::as_bytes`（段階結果のバイト列解析・正規バイト列変換。中で呼ぶ `attractor::bytes::equal` も辿られる）
- `attractor::handler::built_in_handler_type::BuiltInHandlerType::parse_bytes`、`BuiltInHandlerType::as_bytes`、`attractor::handler::handler_type::HandlerType::classify_bytes`、`HandlerType::resolve_bytes`（組み込みハンドラ名のバイト列解析・正規バイト列変換、組み込み／独自ハンドラの排他的振り分け、および `type` 属性による `shape` 由来ハンドラの上書き解決。中で呼ぶ `attractor::bytes::equal` と `Shape::handler_type` も辿られる）
- `attractor::handler::custom_handler_type::CustomHandlerType::check_bytes`（独自ハンドラ名のバイト列検証。空文字と組み込み 9 種を拒否し、空白のみを含むそれ以外の非空バイト列を受理する。中で呼ぶ `BuiltInHandlerType::parse_bytes` と `attractor::bytes::equal` も辿られる）
- `attractor::decimal::leading_digit_count` と `attractor::decimal::decimal_value`（`EdgeWeight`・`MaxRetries`・`Timeout` が共有する ASCII 10 進数字列の先頭数字長と `u64` 10 進値変換。中で呼ぶ `attractor::decimal::is_ascii_digit` も辿られる）
- `attractor::graph::Graph::new`、`attractor::node::Node::new`、`Node::display_name`、`NodeLabel::parse`、`EdgeLabel::parse`（グラフの組み立てと node の既定値。中で呼ぶ `occurrences`、`HandlerType::resolve`、`Shape::handler_type`、`NodeId::as_str` も辿られる）
- `attractor::pipeline::Pipeline::new`、`Pipeline::start`、`Pipeline::exit`（開始と終端の選び方、到達性、理由の収集。中で呼ぶ `find_start_node`、`find_exit_node`、`reachable_ids`、`Graph::new`、`attractor::bytes::equal` なども辿られる）

`crates/fraktory-dot` は、DOT のファイルを読むライブラリです（[attractor-dot.md](design/attractor-dot.md)）。起点は入口の `parsed_graph::ParsedGraph::parse` の1つで、`lexer`、`string_literal`、`parser`、`build` のすべての関数がここから辿られます。呼び出す `fraktory-domain` の関数は、Charon の `--include fraktory_domain` で中身まで変換します。生成物に入るその写しは `fraktory_dot.fraktory_domain` の名前空間にあり、`FraktoryDomain.lean` の定義とは別のものです。`FraktoryDot.lean` には、生成の後で `scripts/verify-lean.sh` が `cargo xtask import-domain`（`xtask/src/import_domain.rs`）を呼び、`FraktoryDomain` の import を1行足します。足す場所は、前後の改行を含む `\npublic import Aeneas\n` の直後です。`fraktory_tool_decision::mutate_model::Occurrence::of` で数え、ちょうど1か所でなければ、ファイルを変えずに失敗します。2つのファイルが同じ型から同じ名前の instance を作るため、import がないと一緒に読み込めません。中身のない宣言になるのは、`parser` と `build` が使う標準ライブラリの関数と型だけです。`lexer` と `string_literal` からは1つも届きません。

`crates/fraktory-tool-decision` は、開発のツールの判断のライブラリです（[tooling.md](tooling.md)）。変換するのは次の関数です。

- `merge_pr::decide`（マージの判断。中で呼ぶ `CommitId::same`、`CodeRabbitCheck::review_completed`、`code_rabbit_completed`、`code_rabbit_wait_secs`、`shorter` も辿られる）
- `merge_pr::checks::CheckState::of`（必須のチェックの実行ごとの bucket の要約）
- `merge_pr::Reason::outcome`（理由ごとの結果の語）
- `merge_pr::repository::RepositorySource::of`（`GH_REPO` のバイト列からリポジトリの取得元を決める。中で呼ぶ `find_slash`、`is_valid`、`all_allowed_bytes`、`is_allowed_byte`、`is_github_com`、`holds_ascii_lower_at` も辿られる）
- `gate::decide`、`gate::Reason::outcome`、`gate::GateKind::target_rule`（検査ゲートの Outcome の判断）
- `gate::TargetRule::any`、`gate::TranslateDir::readable`（差分から対象を決める処理と、`verify-lean.sh` の translate の行の読み方）
- `gate::StderrPlan::new` と `written`（標準エラーに出す量）
- `gate::failure_points_at_change`、`gate::BaseChoice::of`（red の失敗の場所の読み方と、base の候補の選び方）
- `mutate_model::judge`、`mutate_model::Verdict::rejected`、`mutate_model::Expectation::other_item`（変異の拒否の判定と自己検査の対照）
- `mutate_model::Occurrence::of`、`mutate_model::MismatchAt::read`（置き換え元の出現回数と、cargo test 出力からの最初の食い違いの読み取り）
- `mutate_model::changes::decide`、`mutate_model::changes::Reason::runs`、`mutate_model::changes::any_relevant`（CI で変異検査を走らせるかの判定）
- `mutate_model::shard::parse_shard_count`、`effective_shard_count`、`shard_for_item`、`item_in_shard`、`next_item_in_shard`、`mutate_model_gate_passes`、`ShardSpec::parse`（動的シャード数解析・LPT 分割・順序保存列挙・Anti-skip ゲート判定）
- `workflow::test_merge`、`workflow::merge_group_head`、`workflow::pull_request_base`（CI の checkout が、イベントの名指すコミットか。PR の検査がどのコミットと比べるか）
- `workflow::lean_changes::BaseSource::of`、`workflow::lean_changes::decide`、`workflow::lean_changes::Reason::runs`、`workflow::lean_changes::any_relevant`（CI で Lean の検査を走らせるか）
- `workflow::all_succeeded`、`workflow::queue_pr_number`（`Fraktory CI Gate` の集約と、マージキューの PR 番号。中で呼ぶ `succeeded` も辿られる）
- `workflow::trivy::Finding::new`、`workflow::trivy::occurrences`、`workflow::trivy::decide`、`workflow::trivy::Verdict::passes`（Trivy の結果を数えるか、ID ごとの件数、失敗にするか。中で呼ぶ `Finding::counted` と `any_counted` も辿られる）
- `workflow::weekly::decide`、`workflow::weekly::Reason::runs`（schedule で main が進んだか）
- `workflow::weekly::Durations::of`、`workflow::weekly::checker_ms`、`workflow::weekly::explored_states`、`workflow::weekly::explore_ms`、`workflow::weekly::starts_checker`（Veil の検査の所要時間の分け方と、ログから読む数。中で呼ぶ `last_number` も辿られる）
- `license_checks::permits`、`license_checks::LicenseCheck::required`、`license_checks::FileMode::of`、`license_checks::TreeEntry::first_unsupported`（ライセンスの要求を許可するか、どの検査を起動するか、git のモードの分類、検査できない木の項目の検出。中で呼ぶ `TreeEntry::supported` と `Definition::covered` も辿られる。パスから種類を決める `Definition::from_path` は変換せず、単体試験と MBT で確かめる）
- `workflow::quint_changes::QuintBaseSource::of`、`workflow::quint_changes::PathKind::of`、`workflow::quint_changes::decide`、`workflow::quint_changes::mark_dependents`（CI が Apalache で検査するモデルの選択。中で呼ぶ `ModelImport::is_ordered` なども辿られる）
- `workflow::main_failure_issue::decide`、`workflow::main_failure_issue::validate_workflow_registry`（`main` のジョブの結果で Issue をどうするかと、workflow の一覧の検査。中で呼ぶ `report_failure`、`close_recovered`、`all_failures_recovered`、`TrackedIssue::tracks_job`、`FailureComparison::recovers` も辿られる）
- `local_gate::plan::is_prod_rust`（形式検証の証拠が必要な本番 Rust のパス判定）
- `local_gate::mode::decide_apalache_jobs`（手元では常に 1、GitHub Actions では 1〜3 の並列数を返す）
- `local_gate::evidence::decide`、`parse_exemption_line`、`has_reserved_val_invariant`（`Lean 対象外` 厳格 4 類パーサ、証拠判定、`val invariant` 予約語検査）
- `req_trace::decide::decide_tag_site`、`decide_tag_target`、`decide_requirement_coverage`、`decide_section_coverage`、`decide_section_row_reason_ok`、`is_running_test`、`is_valid_section_id`、`opens_as_ears`、`check_ears_statement`、`ArtifactKind`、`RequirementStatus`、`RequirementIdSpan`、`TagSpan`、`EarsType`、`EarsReport`、`SectionHandling`（`tools/req-trace` から切り出した要求トレーサビリティ・EARS 形式・節被覆・テスト配置の純粋判定とバイト列パーサ）
- `package_cohesion::classify`（追跡しているパスの役割の分類と、ルートの欠けの報告。中で呼ぶ `InventoryGap::first`、`Role::of`、`TrackedPath` の判定も辿られる）
- `package_cohesion::find_violations`、`package_cohesion::CohesionViolation::directory`、`CohesionViolation::prefix`、`CohesionViolation::members`、`CohesionViolation::count`（末端を 20 件より多く直下に置くディレクトリと、その中の 5 件より多いファイルが共有する接頭辞の違反と、その読み出し）
- `quint_lean::decide::decide_definition_mode`、`is_invariant_definition`、`decide_let_binding`、`decide_var_access`、`decide_state_arg`、`decide_action_call`、`decide_tuple_arity`、`is_valid_tuple_item_index`、`decide_record_match`、`decide_itf_invariant`、`is_plain_ascii_ident`、`is_lean_keyword`、`needs_lean_quoting`、`is_generated_name`、`is_atomic_term` および各判定型（`TranslationMode`、`QualifierKind`、`ModeVerdict`、`LetBindingVerdict`、`StateArgVerdict`、`ActionCallVerdict`、`TupleSupportVerdict`、`RecordMatchVerdict`、`ItfInvariantVerdict`、`OpcodeCategory`）（`crates/quint-lean` から切り出した Quint→Lean 翻訳の純粋判定とバイト列分類）

`crates/fraktory-domain` の crate 全体を変換すると、生成物が Lean でビルドできません（「適用範囲の制約」）。`NodeId`・`Shape`・`FidelityMode`・`ReasoningEffort`・`StageStatus`・`BuiltInHandlerType`・`HandlerType`・`CustomHandlerType`・`Timeout`・`NodeLabel`・`EdgeLabel` 以外の未移行型の `parse` は、文字列の関数が axiom になるため引き続きプロパティベーステストで守ります（[testing.md](testing.md)）。`NodeId::parse` は規則の検査をバイト列の `check_identifier` に切り出して証明し、`parse` 本体は中で呼ぶ axiom（`str::as_bytes` と `String` の `From<&str>`）の振る舞いを前提にした形で証明します。`Shape`・`FidelityMode`・`ReasoningEffort`・`StageStatus`・`BuiltInHandlerType` はバイト列の `parse_bytes` と `as_bytes`（および内部の `attractor::bytes::equal`）を切り出して標準 3 公理のみで証明し、`HandlerType` は組み込み／独自振り分けを `classify_bytes`、`CustomHandlerType` は独自ハンドラ名の検証を `check_bytes` として切り出して標準 3 公理のみで証明します。`Timeout` は `NonZeroU64` を通らない `parse_millis_bytes`・`TimeUnit::parse_bytes`・`TimeUnit::millis`・`TimeUnit::millis_of`・`TimeUnit::largest_dividing` を切り出して標準 3 公理のみで証明し、外側の `parse(&str)`・`parse_bytes(&[u8])`・`Display` はこれらへ委譲します。

`Graph`、`Node`、label の証明は**前提つき**です。Aeneas が中身のない宣言にする標準ライブラリの関数の振る舞い（`String` の `==` と `clone`、`Option` の `clone`、`String` の `deref`、`str::is_empty`、`String` の `From<&str>`）と、理由の並びの長さが `usize` に収まること（`Fits`。node の数 + 辺の数 × 2 が `usize::MAX` 以下）を、使う定理の前提に置きます。前提そのものは証明していません。関数の振る舞いは、Rust の単体試験、PBT、MBT で実際の動きを確かめます。`Fits` は試験では確かめず、`Vec` の大きさの上限（`isize::MAX` バイト）と要素の大きさから成り立つと判断しています。この宣言に触れてよい証明ファイルは、`xtask/src/lean_audit.rs` の表がファイルと宣言の組で決めます。

定理に前提を置くときは、その前提が成り立つ例を Lean で証明する。成り立たない前提の定理は、何も示していない。
例は、中身のない宣言を引数に置き換えた形の前提について、実際に計算できる関数で作ります。`Dot/Build.lean` の `StringOpsModel` と `stringOpsModel_satisfiable` がその形です。

`Pipeline` の証明も前提つきです。`Graph` と同じ標準ライブラリの関数の振る舞い（`StringModel`。`String` の `==` と `clone`、`Option` の `clone`）に、`String` の `deref` と `str::as_bytes` の振る舞い（`BytesAre`）を足し、`Fits` は node の数 × 2 + 辺の数 × 4 + 2 が `usize::MAX` 以下とします。開始と終端の綴りの定理は、`BytesAre` が渡す id ごとのバイト列（`utf8`）についてのものです。このバイト列が id の文字列の UTF-8 であることは、Rust の型、試験、MBT が守ります。

`StringModel` と `BytesAre` を同時に満たす関数があることは、`Pipeline.lean` の `graph_string_model_and_bytes_are_jointly_satisfiable` で証明しています。中身のない宣言を引数に置き換えた `StringModelOps` と `BytesAreOps` を、文字列の比較、値をそのまま返す `clone`、UTF-8 のバイト列を返す関数で満たします。元の前提と同じ形であることは、`stringModelOps_iff` と `bytesAreOps_eq` が示します。示すのは前提どうしが矛盾しないことだけで、Rust の標準ライブラリの関数が前提のとおりに動くことは示しません。長さの前提の `Fits` も、この例には含みません。

モデル（`models/attractor/pipeline.qnt`）の `reachable`（辺で閉じた id の集合）と Lean の `Reaches`（反射推移閉包 `Relation.ReflTransGen`）が同値であることは、Lean では証明していません。

検証対象をテストのコードに置く案は採りませんでした。固定している Charon 0.1.332 にはテストのコードだけを変換するオプション（`--test`）がありません。`charon cargo -- --lib --tests` で試したところ、結合テストが使う `quint_connect` や `serde` まで変換対象に入り、LLBC が約33万行になりました。

## 構成

- `crates/fraktory-domain/src/`、`crates/fraktory-dot/src/`、`crates/fraktory-tool-decision/src/` は、変換する Rust のコードです。
- `verification/lean/` は Lean のプロジェクトです。`lakefile.toml` で Aeneas の Lean ライブラリを、`lake-manifest.json` で mathlib などの依存をコミット単位で固定しています。
- `verification/lean/FraktoryVerification/Generated/` には、Aeneas が生成した Lean のファイルを置きます。crate ごとに1つのファイル（`FraktoryDomain.lean`、`FraktoryDot.lean`、`FraktoryToolDecision.lean`）になります。証明がどのコードについてのものかをレビューで読めるように、生成したファイルもコミットします。手で編集してはいけません。
- `verification/lean/FraktoryVerification/Attractor/` は、生成されたコードについての証明です。型ごとに `Bytes.lean`、`Decimal.lean`、`MaxRetries.lean`、`Timeout.lean`、`EdgeWeight.lean`、`NodeId.lean`、`Shape.lean`、`FidelityMode.lean`、`ReasoningEffort.lean`、`StageStatus.lean`、`HandlerType.lean`、`CustomHandlerType.lean`、`Label.lean`、`Node.lean`、`Graph.lean`、`Pipeline.lean` を置きます。
- `verification/lean/FraktoryVerification/Dot/` は、DOT を読む処理についての証明です。文字列を `StringLiteral.lean`、空白とコメントを `Blank.lean`、字句を1つ読む関数を `Lexer.lean` に置きます。この3つは文字列の構文の規則なので、対応する Quint のモデルはありません。文から node と辺を作る `build` の定理は `Build.lean` に置き、名前を `models/attractor/dot.qnt` の不変条件とそろえます。`parser` には定理がありません。
- `verification/lean/FraktoryVerification/Tooling/` は、ツールの判断についての証明です。マージの判断の証明を `MergePr.lean` に、検査ゲートの判断の証明を `Gate.lean` に、変異検査の判断の証明を `MutateModel.lean` に、変異トレース読込順一意性検査の集計判定の証明を `MutateModelTraceOrder.lean` に、workflow の判断の証明を `Workflow.lean` に、キューの項目と履歴の対応の証明を `Queue.lean` に、security と週1回の検証の判断の証明を `SecurityWeekly.lean` に、本番 Rust のパス判定、形式検証の証拠、Lean の公理監査、Apalache の並列数の証明を `LocalGate.lean` に、要求トレーサビリティの判断の証明を `ReqTrace.lean` に、`main` の失敗を Issue にする判断の証明を `MainFailureIssue.lean` に、Quint のモデルの検査を選ぶ判断の証明を `QuintChanges.lean` に、コミットの文の判断の証明を `CommitMessage.lean` に、手元のホームのパスの判断の証明を `HomePath.lean` に、追跡しているパスの役割の判断の証明を `PackageCohesion.lean` に、ディレクトリの直下の末端と、接頭辞を共有するファイルの上限の証明を `PackageCohesionLimits.lean` に置きます。`CommitMessage.lean` と `HomePath.lean` は文字列の構文の規則なので、対応する Quint のモデルがありません。`Gate.lean`、`MutateModel.lean`、`MutateModelTraceOrder.lean`、`Workflow.lean`、`SecurityWeekly.lean`、`LocalGate.lean`、`ReqTrace.lean`、`PackageCohesion.lean`、`PackageCohesionLimits.lean` の定理は対応する Quint モデル（`models/tooling/gate.qnt`、`models/tooling/mutate_model.qnt`・`mutate_model_shard.qnt`、`models/tooling/mutate_model_trace_order.qnt`、`models/tooling/workflow_ops.qnt`・`workflow_ci.qnt`・`workflow_gate_veil.qnt`、`models/tooling/security_weekly.qnt`、`models/tooling/local_gate.qnt`、`models/tooling/req_trace.qnt`、`models/tooling/package_cohesion.qnt`、`models/tooling/package_cohesion_limits.qnt`）の不変条件と同じ名前で、各定理の説明の `Quint:` の行が対応する不変条件を指します。`MergePr.lean` の定理は #46 からの名前を保ち、`models/tooling/merge_pr.qnt` の不変条件を各定理の説明の `Quint:` の行で指します。
- `verification/lean/FraktoryVerification/Quint/` は、Quint のモデルから生成した命題と、その証明です。Aeneas の生成物とは別の仕組みで、生成物は `Quint/Generated/` に置きます。翻訳の表と検査は [quint-lean.md](quint-lean.md) にあります。
- `scripts/verify-lean.sh` は、変換から証明の検査までを流すスクリプトです。

## 準備と実行

リポジトリのルートで次を実行します。

```sh
mise trust
mise run verify-lean
```

`scripts/verify-lean.sh` は入口でマシン全体で1本だけの Lean のロックを取り、ほかの Lean が終わるのを待ってから流れます。詳細は [tooling.md](tooling.md) の「Lean のロック」にあります。

`verify-lean` は Lean のファイルを生成し直してから証明を検査します。Rust のコードを変えたら、生成し直されたファイルもコミットします。用途に合わせて、次の形でも実行できます。

| コマンド | すること |
| --- | --- |
| `mise run verify-lean generate` | Lean のファイルを生成し直すだけ |
| `mise run verify-lean check-generated` | 生成し直し、コミット済みのファイルと違えば失敗する |
| `mise run lean-build` | コミット済みの生成ファイルと証明を検査する（Aeneas と Rust の nightly は使わない） |
| `mise run lean-build --no-cache` | Aeneas の Lean ライブラリもビルド済みのものを使わずにビルドして検査する |

初回は次のものを取得するので時間がかかります。2回目以降は、手元の macOS（Apple Silicon）で十数秒で終わりました。

- Aeneas のリリース（Charon を同梱）と Lean 4.36.0 です。`mise.toml` の `verify-lean` タスクと `lean-build` タスクで固定しています。タスクだけが使う道具として指定しているため、`mise install` や必須の CI では取得しません。
- Charon が使う Rust の nightly ツールチェーン（`nightly-2026-11-25` と `rustc-dev` などのコンポーネント）です。版は `charon toolchain-version` から決まり、スクリプトが `rustup` で入れます。
- mathlib のビルド済みファイルです。`lake exe cache get` で `~/.cache/mathlib` に取得します（約460MB）。`verification/lean/.lake` は展開後に約8GBになります。
- Aeneas の Lean ライブラリのビルド済みファイルです。Aeneas のリリースに含まれるものを `lake build --try-cache` で取得します。

スクリプトは次の順に進み、どこかで失敗すれば0以外で終わります。

1. 実行環境の Lean、`verification/lean/lean-toolchain`、Aeneas が想定する Lean の版が一致することと、`mise.toml` の Aeneas と `lakefile.toml` の Aeneas が同じコミットであることを確かめます。
2. Charon で crate ごとに証明の対象（`domain_start_from`、`dot_start_from`、`tool_decision_start_from`）を LLBC に変換します。生成物は `target/charon` に置き、普段の `target` とは分けます。
3. Aeneas で LLBC を Lean に変換します。`-abort-on-error` を付けているので、変換できない箇所があれば止まります。
4. `lake build --try-cache --wfail` で証明を検査します。証明が通らない場合や、`sorry` が残っている場合は失敗します。

### Rust のツールチェーン

リポジトリの `rust-toolchain.toml` は安定版を指定していますが、Charon は自分の nightly を使います。`cargo build` や `cargo test` は従来どおり安定版で動きます。

### エディターで証明を書く場合

`verification/lean/lean-toolchain` に Lean の版を書いているので、elan を使うエディターの Lean 拡張でも同じ版が選ばれます。先に `mise run verify-lean` を一度実行して、生成されたファイルと依存を用意してから `verification/lean` を開きます。

## 証明している性質

どれも、すべての入力で panic しない（`ok` を返す）ことを含みます。

| 関数 | 性質 | 証明 |
| --- | --- | --- |
| `MaxRetries::total_attempts` | 値は試す回数 + 1 で、1 以上 2^32 以下。u32::MAX でも 4294967296 を返し、桁あふれしない | `MaxRetries.lean` の `total_attempts_spec`、`total_attempts_at_u32_max` |
| `TimeUnit::millis` | 1単位のミリ秒は、証明の側に書いた仕様の表（1、1000、60000、3600000、86400000）と一致する | `Timeout.lean` の `TimeUnit.millis_spec` |
| `TimeUnit::millis_of` | 量×単位のミリ秒が u64 に収まるなら `Ok` でその値、収まらないなら必ず `Err(Overflow)` | `Timeout.lean` の `TimeUnit.millis_of_spec` |
| `TimeUnit::parse_bytes` | 全 5 種の単位（`ms`/`s`/`m`/`h`/`d`）だけを受理し、空入力は `MissingUnit`、表外非空入力は `UnknownUnit` で拒否し、同じ `Ok` 単位を返す 2 入力は等しい（成功パースに対する単射性） | `Timeout.lean` の `TimeUnit.parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unknown`、`parse_bytes_injective` |
| `TimeUnit::largest_dividing` | どのミリ秒でも panic せず、割り切る単位のうち最大のものを返し、商×単位ミリ秒が元の値と一致する（正のミリ秒なら商も 1 以上） | `Timeout.lean` の `TimeUnit.largest_dividing_spec`、`largest_dividing_exact_quotient` |
| `Timeout::parse_millis_bytes` | どのバイト列でも panic せず、空→`Empty`、非数字開始→`NotDecimal`、単位なし→`MissingUnit`、未知単位→`UnknownUnit` の順で単位エラーを数値エラーより優先して判定し（例: `0x` や桁あふれ数値 + `x` は `UnknownUnit`）、有効な単位を認識した後にのみ桁あふれ→`Overflow`、量 0→`ZeroAmount` で拒否し、正当な入力では `1 ≤ ms` かつ `量 × 単位ミリ秒` を返す | `Timeout.lean` の `Timeout.parse_millis_bytes_spec`、`parse_millis_bytes_ok_positive`、`parse_millis_bytes_accepts_valid`、`parse_millis_bytes_rejects_empty`、`parse_millis_bytes_rejects_non_digit_start`、`parse_millis_bytes_rejects_missing_unit`、`parse_millis_bytes_rejects_zero`、`parse_millis_bytes_rejects_overflow`、`parse_millis_bytes_rejects_unknown_unit` |
| `EdgeWeight` の `Ord::cmp` と `PartialOrd::partial_cmp` | `lt`、`eq`、`gt` は中の i64 の `<`、`=`、`>` と一致する。反射、反対称、推移、全順序。`partial_cmp` は `some (cmp a b)` | `EdgeWeight.lean` の `cmp_spec`、`cmp_refl`、`cmp_antisymm`、`cmp_trans`、`cmp_total`、`partial_cmp_spec` |
| `node_id::check_identifier` | `Ok` を返すことと、バイト列が `[A-Za-z_][A-Za-z0-9_]*`（ASCII）に合うことは同値（`Ok` なら必ず規則を満たし、規則を満たす入力は必ず `Ok`） | `NodeId.lean` の `check_identifier_spec`（補題 `is_identifier_start_spec`、`is_identifier_continue_spec`、`check_identifier_loop_spec`） |
| `NodeId::parse` | `as_bytes` が `b` を返し、`String` の `from` が panic しないなら、`Ok` のとき `b` は規則を満たし、`Err` のとき `b` は規則を満たさない。`check_identifier` のエラーはそのまま返す | `NodeId.lean` の `NodeId.parse_spec`、`NodeId.parse_err` |
| `Graph::new` | 前提（`String` の `==` と `clone`、`Option` の `clone` の振る舞い、`Fits`）の下で、`models/attractor/graph.qnt` の Graph の側の9つの不変条件を満たし、返る理由はモデルの `graphErrors` と順序も含めて一致する | `Graph.lean` の不変条件と同じ名前の9つの定理と `new_spec` |
| `Pipeline::new`、`Pipeline::start`、`Pipeline::exit` | 前提（`Graph::new` と同じ標準ライブラリの関数、`NodeId` の文字列をバイト列にする `String` の `deref` と `str::as_bytes`、`Fits`）の下で、閉路があっても終わり、`models/attractor/pipeline.qnt` の8つの不変条件を満たす。返る理由はモデルの `pipelineErrors` と順序も含めて一致する。着けない node は、辺をたどる関係の反射推移閉包で着けない node とちょうど一致する。作れた Pipeline の `start` と `exit` は panic せず、ただ1つの開始と終端の node を返す | `Pipeline.lean` の不変条件と同じ名前の8つの定理と、`new_spec`、`reachable_ids_spec`、`new_start`、`new_exit`、前提を満たす例の `graph_string_model_and_bytes_are_jointly_satisfiable` |
| `Node::new`、`Node::display_name` | `writtenTypeIsHandler` と `shapeIsGivenOrBox` は、上に挙げた標準ライブラリの関数を使わないので、その前提を置かない。`displayNameIsLabelOrId` は `String` の `deref` が値を返すこと、`nodeIsComplete` はさらに id と書かれた label が空でないことが前提 | `Node.lean` の不変条件と同じ名前の4つの定理と `new_spec` |
| `NodeLabel::parse`、`EdgeLabel::parse` | `str::is_empty` と `String` の `From<&str>` が値を返すという前提の下で、空のときだけ `Empty` で拒み、ほかは `from` の値をそのまま持つ | `Label.lean` の `NodeLabel.parse_spec`、`EdgeLabel.parse_spec` |
| `Shape::handler_type` | 全 9 種の形について panic せず、Attractor §2.8 の対応表および Quint 仕様（`ValueRules.lean`）と一致する。単射・全射（全単射）であり、`Start` は `Mdiamond` だけ、`Exit` は `Msquare` だけに対応する | `Shape.lean` の `handler_type_spec`、`handler_type_eq`、`handler_type_matches_quint`、`handler_type_injective`、`handler_type_surjective`、`handler_type_start_iff`、`handler_type_exit_iff` |
| `Shape::parse_bytes` と `Shape::as_bytes` | 全 9 種の正規バイト列について panic せず、`parse_bytes (as_bytes s) = Ok s`（ラウンドトリップ）、正規バイト列の受理、空入力の `Empty` 拒否、表外非空入力の `UnlistedName` 拒否、単射性・全射性を満たす | `Shape.lean` の `as_bytes_spec`、`as_bytes_injective`、`parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unlisted`、`parse_bytes_roundtrip`、`parse_bytes_injective`、`parse_bytes_surjective` |
| `attractor::bytes::equal` | どのバイト列でも panic せず、2 つのスライスのバイト列が等しいときだけ `true` を返す | `Bytes.lean` の `equal_spec`（補題 `equal_loop_spec`） |
| `FidelityMode::parse_bytes` と `FidelityMode::as_bytes` | 全 6 種の正規バイト列について panic せず、`parse_bytes (as_bytes m) = Ok m`（ラウンドトリップ）、正規バイト列の受理、空入力の `Empty` 拒否、表外非空入力の `UnlistedName` 拒否、単射性・全射性を満たす | `FidelityMode.lean` の `as_bytes_spec`、`as_bytes_injective`、`parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unlisted`、`parse_bytes_roundtrip`、`parse_bytes_injective`、`parse_bytes_surjective` |
| `ReasoningEffort::parse_bytes` と `ReasoningEffort::as_bytes` | 全 3 種の正規バイト列について panic せず、`parse_bytes (as_bytes e) = Ok e`（ラウンドトリップ）、正規バイト列の受理、空入力の `Empty` 拒否、表外非空入力の `UnlistedName` 拒否、単射性・全射性を満たす | `ReasoningEffort.lean` の `as_bytes_spec`、`as_bytes_injective`、`parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unlisted`、`parse_bytes_roundtrip`、`parse_bytes_injective`、`parse_bytes_surjective` |
| `StageStatus::parse_bytes` と `StageStatus::as_bytes` | 全 5 種の正規バイト列について panic せず、`parse_bytes (as_bytes s) = Ok s`（ラウンドトリップ）、正規バイト列の受理、空入力の `Empty` 拒否、表外非空入力の `UnlistedName` 拒否、単射性・全射性を満たす | `StageStatus.lean` の `as_bytes_spec`、`as_bytes_injective`、`parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unlisted`、`parse_bytes_roundtrip`、`parse_bytes_injective`、`parse_bytes_surjective` |
| `BuiltInHandlerType::parse_bytes`・`BuiltInHandlerType::as_bytes`・`HandlerType::classify_bytes`・`HandlerType::resolve_bytes` | 全 9 種の組み込みハンドラ正規バイト列について panic せず、`parse_bytes (as_bytes h) = Ok h` と `classify_bytes (as_bytes h) = Ok (some h)`（ラウンドトリップ）、組み込み名の受理、表外非空入力の独自振り分け（`Ok none`）、空入力の `Empty` 拒否、単射性・全射性を満たす。また `resolve_bytes` は、`type` が非空なら `shape` によらず `type` 由来（組み込み `some h`／独自 `none`）を優先し、空なら `shape` 由来の組み込みハンドラへフォールバックして Quint 仕様（`resolveNodeHandlerName`）と一致する | `HandlerType.lean` の `BuiltInHandlerType.as_bytes_spec`、`as_bytes_injective`、`parse_bytes_spec`、`parse_bytes_accepts_known`、`parse_bytes_rejects_empty`、`parse_bytes_rejects_unlisted`、`parse_bytes_roundtrip`、`parse_bytes_injective`、`parse_bytes_surjective` および `HandlerType.classify_bytes_spec`、`classify_bytes_accepts_built_in`、`classify_bytes_accepts_custom`、`classify_bytes_rejects_empty`、`classify_bytes_roundtrip_built_in`、`classify_bytes_built_in_injective`、`resolve_bytes_spec`、`resolve_bytes_empty_falls_back_to_shape`、`resolve_bytes_built_in_overrides_shape`、`resolve_bytes_custom_overrides_shape`、`resolve_bytes_none_iff_custom`、`resolve_bytes_empty_matches_quint` |
| `CustomHandlerType::check_bytes` | どのバイト列でも panic せず、非空かつ組み込み 9 種と一致しないバイト列（ASCII 空白先頭の非空バイト列を含む）だけを `Ok ()` で受理し、空入力は `Empty`、組み込み 9 種は重なった `BuiltInName h` で拒否し、`HandlerType::classify_bytes` と排他的に整合する | `CustomHandlerType.lean` の `check_bytes_spec`、`check_bytes_accepts_custom`、`check_bytes_rejects_empty`、`check_bytes_rejects_built_in`、`check_bytes_rejects_built_in_as_bytes`、`check_bytes_iff_custom`、`check_bytes_built_in_injective`、`check_bytes_matches_classify_bytes`、`check_bytes_accepts_ascii_whitespace_leading` |
| `attractor::decimal::is_ascii_digit`・`leading_digit_count`・`decimal_value` | どのバイト列でも panic せず、`is_ascii_digit` は `'0'`〜`'9'`（48〜57）だけで `true`、`leading_digit_count` は先頭連続数字長を返し長さ一致と全桁数字が同値・0 と空列または先頭非数字が同値、`decimal_value` は全桁数字かつ `u64::MAX` 以下なら `some` で 10 進値を返し非数字または桁あふれなら `none`、先頭 `'0'` 正規化と `u64::MAX` / `u64::MAX + 1` 境界を満たす | `Decimal.lean` の `is_ascii_digit_spec`、`leading_digit_count_loop_spec`、`leading_digit_count_spec`、`leading_digit_count_eq_len_iff`、`leading_digit_count_zero_iff`、`leading_digit_count_empty`、`decimal_value_loop_spec`、`decimal_value_spec`、`decimal_value_accepts_in_range`、`decimal_value_rejects_non_digit`、`decimal_value_rejects_overflow`、`decimal_value_is_some_iff`、`decimal_value_empty`、`decimal_value_leading_zero`、`decimal_value_at_u64_max`、`decimal_value_at_u64_max_plus_one` |
| `string_literal::read` | 文字列は、エスケープされていない最初の `"` で終わる。値は4つのエスケープ（`\"`、`\n`、`\t`、`\\`）を戻したバイト列になる。ほかの `\x` は、その `\` の位置を付けて拒み、閉じない入力（`\` で終わる入力を含む）も拒む。範囲と値は1通りに決まり、閉じた文字列は必ず読める | `Dot/StringLiteral.lean` の `read_spec`、`read_closed`、`StringChars.unique` |
| `lexer::skip_blank` | 返す位置までは、空白、行コメント、ブロックコメントの並びで、返す位置は空白でもコメントの始まりでもない。行コメントは最初の改行か入力の終わりまで、ブロックコメントは最初の `*/` まで。`*/` がなければ、その `/*` の位置を返す。`/*/` は閉じていない。返す位置は1通りに決まる | `Dot/Blank.lean` の `skip_blank_spec`、`Blanks.unique`、`slash_star_slash_is_unterminated` |
| `lexer::next_token` | 空白とコメントを飛ばした位置が `"` のときだけ文字列を読む。`"` の後に閉じた文字列があれば、中に `//`、`/*`、`*/` があっても、必ずその値と終わりを持つ字句になる。行番号の値と予約語の一覧は示していない（例のテストと PBT で確かめる） | `Dot/Lexer.lean` の `next_token_spec`、`next_token_reads_string` |
| `build::build` | `models/attractor/dot.qnt` の8つの不変条件に、どの長さの文の並びでも対応する。node と辺は文と同じ順、同じ数、同じ行、同じ id で並び、重なる node を残し、辺だけに出る id の node を足さず、誤りがあれば結果がない。この5つは、標準ライブラリの関数が何を返しても成り立つ。書いた値を残して空の `label` と `type` を書かないのと同じに扱うこと、問題のある文があれば拒み、なければ必ず読むこと（panic しない）、最初の問題の行と理由を返すことは、`String` の `as_bytes`・`as_str`・`From<&str>` と `str` の `as_bytes`・`is_empty` が同じバイト列を扱うという前提（`StringModel`）と、属性の値が `Usize.max` バイトに収まるという前提（`AllStringsFit`。Rust の `String` ならいつも成り立つ）の下で示す。`StringModel` のうち `From<&str>` が元の文字列を返すことは、`Usize.max` バイトに収まる文字列だけに求め、この形の前提を満たす関数があることを `stringOpsModel_satisfiable` で証明している。構文の誤り（モデルの `UnsupportedSyntax`）は `build` の入力にないので示していない（MBT と例のテストで確かめる） | `Dot/Build.lean` の不変条件と同じ名前の8つの定理と `stringOpsModel_satisfiable` |
| `merge_pr::Reason::outcome` | 理由ごとの結果の語は、証明の側に書いた表（`OutcomeOf`）と一致する | `MergePr.lean` の `Reason.outcome_spec` |
| `merge_pr::CommitId::same` | `true` を返すことと、2つの id の 20 バイトがすべて等しいことは同値 | `MergePr.lean` の `CommitId.same_spec`（補題 `CommitId.same_loop_spec`） |
| `merge_pr::checks::CheckState::of` | bucket が無いか pending があれば終わっていない。そうでなければ、すべて pass なら成功、pass でないものがあれば失敗 | `MergePr.lean` の `CheckState.of_spec`（補題 `CheckState.of_loop_spec`） |
| `merge_pr::decide` | どの入力でも panic しない | `MergePr.lean` の `decide_no_panic` |
| `merge_pr::decide` | SUCCESS か PARTIAL_SUCCESS を返すのは、マージの前の条件（PR が OPEN、番号なしなら手元の HEAD と一致、Fraktory CI Gate が成功、Codex が読んだ PR の HEAD のレビューを終えた、CodeRabbit のレビューが終わったか 15 分待った、スレッドが 100 件以下で未解決が 0）がすべて通ったときだけ。SUCCESS は、さらに `--dry-run` か、マージを確かめたときだけ | `MergePr.lean` の `decide_success_spec` |
| `merge_pr::decide` | マージ（キューへの投入、`--auto`、通常のマージ）を求めるのは、マージの前の条件がすべて通り、`--dry-run` でないときだけ。固定する HEAD は読んだ PR の HEAD と等しい（Quint の `pinnedHeadIsReadHead`） | `MergePr.lean` の `decide_merge_spec`、`decide_merge_head_spec` |
| `merge_pr::decide` | 未解決のスレッドが1件でもあれば、マージもキューへの投入も求めず、SUCCESS も PARTIAL_SUCCESS も返さない（Quint の `unresolvedThreadNeverMerges`） | `MergePr.lean` の `decide_unresolved_spec` |
| `merge_pr::decide` | マージの前の条件を通り、マージの最後の観測が PR はマージキューにあると言うなら PARTIAL_SUCCESS（Quint の `queuedIsPartialSuccess`、#65） | `MergePr.lean` の `decide_queued_is_partial_success` |
| `merge_pr::decide` | `gh pr merge`（`--auto` か通常のマージ）を求めるのは、base にマージキューが無いと読めたときだけ（Quint の `mergeQueueNeverAutoMerges`、#65） | `MergePr.lean` の `decide_merge_queue_never_auto_merges` |
| `merge_pr::CodeRabbitCheck::review_completed` | `true` を返すことと、check が `completed` で結論が `success` であることは同値（`neutral` と `skipped` は終わった扱いにしない） | `MergePr.lean` の `CodeRabbitCheck.review_completed_spec`（`decide` の側は `code_rabbit_completed_spec`） |
| `merge_pr::decide` の `code_rabbit_wait_secs` | 待った秒数が 900 に届かないことと、CodeRabbit を 15 分待っていないことは同値。Ready の時刻か最初の CI の時刻を読めなければ、待ったことにならない | `MergePr.lean` の `code_rabbit_wait_secs_spec`（補題 `shorter_spec`） |
| `merge_pr::decide` | 進む（マージ、キューへの投入、CodeRabbit を飛ばすコメントを求めるか、SUCCESS か PARTIAL_SUCCESS を返す）のは、Fraktory CI Gate が成功し、Codex が読んだ PR の HEAD のレビューを終え、スレッドが 100 件以下で未解決が 0 のときだけ（Quint の `mergeNeedsGateCodexAndThreads`、#265） | `MergePr.lean` の `decide_gate_codex_and_threads_spec`（補題 `decide_proceeds_spec`） |
| `merge_pr::decide` | Codex が読んだ PR の HEAD のレビューを終えていなければ、待った時間に関係なく進まない（Quint の `mergeNeedsCodexOnHead`、#265） | `MergePr.lean` の `decide_codex_required_spec` |
| `merge_pr::decide` | CodeRabbit のレビューが終わっておらず、Ready、最初の CI、CodeRabbit の check からの経過のどれか1つでも 900 秒に届かなければ進まない（Quint の `mergeNeedsCodeRabbitOrWait`、#265） | `MergePr.lean` の `decide_code_rabbit_wait_spec` |
| `merge_pr::decide` | CodeRabbit を飛ばすコメントを求めるのは、マージの前の条件がすべて通り、`--dry-run` でなく、CodeRabbit のレビューが終わっていないときだけ。コメントに書く HEAD は読んだ PR の HEAD と等しい（Quint の `skipCommentNeedsEveryCheck`、#265） | `MergePr.lean` の `decide_skip_comment_spec` |
| `merge_pr::decide` | マージを求めるときと、`--dry-run` でなく SUCCESS か PARTIAL_SUCCESS を返すときは、CodeRabbit のレビューが終わったか、飛ばすことを PR に残してある（Quint の `skippedCodeRabbitNeedsComment`、#265） | `MergePr.lean` の `decide_skip_recorded_spec` |
| `merge_pr::decide` | HEAD の確認と Fraktory CI Gate を通っても、ボットのレビューがマージを止めるなら RETRY（Quint の `unfinishedReviewRetries`、#265） | `MergePr.lean` の `decide_unfinished_review_spec` |
| `merge_pr::repository::RepositorySource::of` | どの入力でも panic しない。空でない入力は `Remote` にならない（`Remote` は空の入力のときだけ）。`GhRepo` を返すとき、`owner` と `name` は入力値の中の空でない範囲であり、許可された文字（`A-Z`、`a-z`、`0-9`、`-`、`_`、`.`）だけからなり、`.` と `..` ではない。`on_github_com` が真なら、先頭に `/` で区切られた有効なホストがあり、そのホストは `github.com` であるか末尾が `.github.com` である（ASCII の大文字小文字を区別しない。空のラベルの `.github.com` も含む、#68） | `MergePr.lean` の `RepositorySource.of_no_panic`、`RepositorySource.of_nonempty_not_remote`、`RepositorySource.of_gh_repo_segments`、`RepositorySource.of_on_github_com_host`（主定理 `RepositorySource.of_spec`、補題 `is_allowed_byte_spec`、`all_allowed_bytes_spec`、`is_valid_spec`、`find_slash_spec`、`holds_ascii_lower_at_spec`、`is_github_com_spec`） |
| `merge_pr::decide` | PR が OPEN で HEAD の確認を通り、Fraktory CI Gate が終わっていなければ RETRY | `MergePr.lean` の `decide_not_finished_spec`、`decide_ci_gate_not_finished_spec` |
| `merge_pr::decide` | 求めるのは、まだ観測していないものだけ（呼び出し側のループが観測の種類の数の10回以内で止まる。Quint の `observationLoopStops`） | `MergePr.lean` の `decide_observe_spec` |
| `gate::Reason::outcome` | 理由ごとの結果の語は、証明の側に書いた表（`GateOutcomeOf`）と一致する | `Gate.lean` の `Reason.outcome_spec` |
| `gate::decide` | どの入力でも panic しない | `Gate.lean` の `decide_no_panic` |
| `gate::decide` | 対象のファイルが1つも無いゲートは、red なら RETRY、rust 以外のほかのゲートなら SKIPPED で終わり、SUCCESS にならない（Quint の `noTargetIsSkipped`） | `Gate.lean` の `noTargetIsSkipped` |
| `gate::decide` | 検査が1つでも失敗したら、SUCCESS も PARTIAL_SUCCESS も返さない（Quint の `failedCheckNeverSucceeds`） | `Gate.lean` の `failedCheckNeverSucceeds` |
| `gate::decide` | SUCCESS は、ゲートのすべての検査が通ったときだけ返す（Quint の `successNeedsEveryCheck`） | `Gate.lean` の `successNeedsEveryCheck` |
| `gate::decide` | 求めるのは、まだ観測していないものだけ（`cargo xtask gate` のループが止まる） | `Gate.lean` の `decide_observe_spec` |
| `gate::StderrPlan::new` と `written` | どの理由の行の長さとログでも panic せず（`StderrPlan` と `LineSpan` のフィールドは crate の外から書けないので、`written` に渡る計画は必ず `new` が作ったもの）、書く量は 21,840 バイト以下で、その3倍に標準出力の語を足しても 65,536 バイトを超えない（Quint の `stderrWithinLimit`） | `Gate.lean` の `stderrWithinLimit`（補題 `new_spec`、`written_spec`、`tail_start_spec`、`line_end_spec`） |
| `gate::TargetRule::any`、`gate::TranslateDir::find` と `readable`、`gate::failure_points_at_change`、`gate::BaseChoice::of`、`gate::GateKind::target_rule` | どの入力（変更したファイルの一覧、`verify-lean.sh`、ログ、ref の候補の数）でも panic しない | `Gate.lean` の `any_no_panic`、`find_spec`、`readable_no_panic`、`failure_points_no_panic`、`base_choice_no_panic`、`target_rule_spec` |
| `mutate_model::judge`、`mutate_model::Verdict::rejected` | どの入力でも panic せず、違反した不変条件の集合が宣言と一致し、かつ MBT が宣言した action と項目で最初に食い違ったときだけ拒否できたと数える（Quint の `rejectedNeedsSameInvariants`、`rejectedNeedsMbtMismatch`、`matchingMutantIsRejected`） | `MutateModel.lean` の `judge_no_panic`、`rejectedNeedsSameInvariants`、`rejectedNeedsMbtMismatch`、`matchingMutantIsRejected`（補題 `same_counts_spec`、`mbt_verdict_spec`、`judge_spec`、`rejected_spec`、`rejectedBy_spec`） |
| `mutate_model::Expectation::other_item` と自己検査の対照 | どの入力でも panic せず、拒否できた変異の観測で宣言の項目を替える対照1や不変条件を1つ抜く対照2は拒否と判定されない。一方「落ちれば拒否」に退化した判定（`anyFailureRejects`）は対照1でも拒否と数えて自己検査で捕まる（Quint の `controlsAreNotRejected`） | `MutateModel.lean` の `other_item_spec`、`controlsAreNotRejected`、`selfCheckCatchesAnyFailureJudge` |
| `mutate_model::Occurrence::of`、`mutate_model::MismatchAt::read` | どのバイト列でも panic しない | `MutateModel.lean` の `of_no_panic`、`read_no_panic` |
| `mutate_model::changes::decide`、`Reason::runs`、`any_relevant` | どの入力でも panic せず、まだ観測していない項目だけを求め、base が空か `0` だけ・またはコミットでなければ必ず走らせ（`Reason.runs = ok true`）、飛ばす（`Reason.runs = ok false`）のは base が空でも `0` だけでもなくコミットかつ関係するファイルが未変更と観測したときだけ（Quint の `noBaseRuns`、`skipNeedsNoRelevantChange`） | `MutateModel.lean` の `decide_observe_spec`、`noBaseRuns`、`skipNeedsNoRelevantChange`、`any_relevant_spec` |
| `mutate_model::changes::any_relevant` と `decide` | 任意の定義について、イベント判定が PR 以外、比較不能、共通の変更、対象への一致のいずれかなら実行する。空でない対象への一致は、完全一致または直後が `/` の前方一致と同値。イベント判定には取り出した `same`、共通の変更には `common`、一覧の区切りには `path_end` を使う。定義の列挙と参照先の網羅性は証明の対象外 | `MutateModel.lean` の `relatedDefinitionsRun`、`requiredChangeRuns`、`under_range_exact_spec`、`any_relevant_spec` |
| `workflow::merge_group_entries` | 任意の長さの一覧と履歴について、返した範囲の各項目には base と head を結ぶ空でない区間があり、履歴の各位置はちょうど 1 区間に属する。同じ区間を一覧の順に並べると、最初は位置 0 から始まり、各区間の終わりが次の始まりとなり、最後は履歴の末尾で終わる。末尾の番号は ref と、末尾の head はイベントと一致する | `Queue.lean` の `queueCoversHistoryOnce`、`queuePreservesOrderAndRef` |
| `workflow::test_merge`、`workflow::merge_group_head` | どの入力でも panic せず、見出しの親の数え上げ（`parent_count`）が `n` を返すとき、テストマージと認めるのは、base、head、第 1 親が空でなく、`n` が 2 で、checkout の第 1 親鎖が第 1 親で始まって base を含み、main の第 1 親鎖が第 1 親を含むとき、またそのときに限る（親の行の読み方は証明せず、数え上げの結果を仮定に置く）。マージキューの checkout を認めるのは、head が空でなく checkout と同じバイト列のときだけ（Quint の `testMergeNeedsActualBaseThenHead`、`testMergeNeedsEventBaseInFirstParentChain`、`testMergeNeedsActualBaseOnMain`、`matchingTestMergePasses`、`groupHeadNeedsSameCommit`） | `Workflow.lean` の `testMergeNeedsActualBaseOnMain`、`groupHeadNeedsSameCommit` |
| `workflow::pull_request_base` | どの入力でも panic せず、テストマージの第 1 親と比べるのは base の ref がちょうど `main` のときだけで、ほかの ref ではイベントの base と比べる（Quint の `writtenBaseIntoMainIsVerifiedFirstParent`、`verifiedTestMergeWritesItsFirstParent`、`otherBranchWritesEventBase`） | `Workflow.lean` の `pullRequestBaseIntoMainUsesTheTestMerge` |
| `workflow::lean_changes::decide`、`Reason::runs`、`any_relevant`、`BaseSource::of` | どの入力でも panic せず、まだ観測していない項目だけを求め、base が空か `0` だけ・またはコミットでなければ必ず走らせ、飛ばすのは base がコミットで関係するファイルが変わっていないと観測したときだけで、そのときは必ず飛ばす（Quint の `leanNoBaseRuns`、`leanOtherEventsRun`、`leanSkipNeedsNoRelevantChange`、`leanUnchangedSkips`） | `Workflow.lean` の `lean_decide_observe_spec`、`leanNoBaseRuns`、`leanSkipNeedsNoRelevantChange`、`leanUnchangedSkips`、`lean_any_relevant_no_panic`、`of_no_panic` |
| `workflow::veil_changes::decide`、`VeilBaseSource::of`、`any_relevant` | 標本の定数と到達状態の範囲の全状態検査（Veil、Lean カーネル証明とは別系統）を実行するか判定する。`pull_request` と `merge_group` 以外（`push`・`workflow_dispatch` 等）および base 不明時は必ず走らせ（Fail Closed）、飛ばすのは base がコミットで対象ファイルが未変更のときだけ（Quint の `veilNoBaseRuns`、`veilOtherEventsRun`、`veilSkipNeedsNoRelevantChange`、`veilUnchangedSkips`） | `Workflow.lean` の `veilNoBaseRuns`、`veilOtherEventsRun`、`veilSkipNeedsNoRelevantChange`、`veilUnchangedSkips` |
| `mutate_model::shard`（`parse_shard_count`、`effective_shard_count`、`shard_for_item`、`item_in_shard`、`next_item_in_shard`、`mutate_model_gate_passes`、`ShardSpec::parse`） | どの入力でも panic せず（`ShardSpec::parse` はスライス長が `usize::MAX` 未満の入力を前提とする）、`parse_shard_count` は空文字で既定値 `4`・受理値は必ず `1..=16`、動的シャード割当は `item_count = 0` または `requested_shards = 0` で有効数 `0`・結果 `none`、正の入力では全定義を `0..min(item_count, min(requested_shards, 16))` へ一意に被覆（重複ゼロ）し、`next_item_in_shard` は元のソート順を厳密単調増加に保ちつつ指定シャードの定義を飛ばさず列挙し（非スキップ性）、`mutate_model_gate_passes` は計画成功・非空シャード数・全シャード成功の 3 条件すべてを満たすときだけ `true`（Anti-skip）（`models/tooling/mutate_model_shard.qnt` の `shardPartitionAndOrderValid`、`shardGateAntiSkip`） | `MutateModel.lean` の `shardPartitionAndOrderValid`、`shardGateAntiSkip`、`parse_shard_count_empty`、`parse_shard_count_bounds`、`shard_for_item_covers_all`、`item_in_shard_unique`、`shard_for_item_deterministic`、`next_item_in_shard_ordered`、`next_item_in_shard_no_skip`、`mutate_model_gate_anti_skip`、`shard_spec_parse_bounds` |
| `mutate_model::trace_order`（`TraceOrderInput::new`、`TraceOrderVerdict::is_unique`、`aggregate_counts`、`decide`、`decide_verdicts`） | どの入力でも panic せず、`aggregate_counts` は `verdicts.len() > u32::MAX` を `None` で拒否し、スライス全要素を 4 分類へ集計、`u64` 合算でオーバーフローせずに件数整合を判定し、未変異成功・非空トレース・件数一致・判読不能 0 件・宣言外食い違い 0 件・一致 1 件以上の全 6 条件を満たすときだけ `Unique`（`is_unique = true`）を返す（`models/tooling/mutate_model_trace_order.qnt` の `uniqueIffAllConditionsHold`、`verdictIsUniqueMatchesFlag`、`unmutatedFailedRejects`、`unreadableOrDiffersNeverUnique`、`verdictListUniqueIffEveryTraceValid`） | `MutateModelTraceOrder.lean` の `uniqueIffAllConditionsHold`、`verdictIsUniqueMatchesFlag`、`unmutatedFailedRejects`、`unreadableOrDiffersNeverUnique`、`verdictListUniqueIffEveryTraceValid` |
| `workflow::all_succeeded`、`workflow::succeeded` | `Fraktory CI Gate` を通すのは、先頭 6 件（`ci`・`check`・`quint`・`veil`・`aislop`・`lean`）がどれもちょうど `success` で、かつ `qnt_mutants` がちょうど `success` か（`pull_request`・`merge_group` の双方で）空文字のときだけ。ジョブの結果を成功と読むのは、ちょうど `success` のときだけ（Quint の `gatePassesOnlyWhenAllSucceed`、`statusSuccessOnlyOnSuccess`） | `Workflow.lean` の `gatePassesOnlyWhenAllSucceed`、`statusSuccessOnlyOnSuccess`（補題 `equal_spec`） |
| `workflow::queue_pr_number` | どの ref でも panic せず、番号を返すなら、番号は空でなく ref の中にある（Quint の `queueNumberNeedsQueueRef` の一部） | `Workflow.lean` の `queueNumberNeedsQueueRef` |
| `workflow::trivy::Finding::new`、`Finding::counted` | `status_fail` を立てるのは Status がちょうど `FAIL` のときだけ。数えるのは、脆弱性と秘密の全部と、`status_fail` の立った設定の誤り（Quint の `trivyMisconfigurationNeedsFail`） | `SecurityWeekly.lean` の `new_spec`、`counted_spec`、`trivyMisconfigurationNeedsFail` |
| `workflow::trivy::decide`、`Verdict::passes` | レポートが無いか空なら MissingReport。あれば、数える結果があるときだけ Found、無ければ Clean。失敗にしないのは Clean のときだけ（Quint の `trivyMissingReportFails`、`trivyFoundIffCounted`、`trivyCleanWithoutCounted`） | `SecurityWeekly.lean` の `trivyMissingReportFails`、`trivyFoundIffCounted`、`passes_spec` |
| `workflow::trivy::occurrences` | どの並びでも panic せず（足し算はあふれない）、その ID の数える結果の数を返す。Found は、ある ID の件数が正であることと同じ（Quint の `trivyCountsAreCountedFindings`、`trivyFoundIffTableHasRows`） | `SecurityWeekly.lean` の `trivyCountsAreCountedFindings`、`trivyFoundIffTableHasRows` |
| `workflow::weekly::decide`、`Reason::runs` | schedule でなければ NotScheduled。schedule なら、前回の head を読む前は ObservePrevious、読んだ後は必ず終わり、今の main と同じなら Unchanged、違えば Moved。動かさないのは Unchanged のときだけで、Unchanged は schedule で前回の head と今の main が同じときだけ（Quint の `changesOtherEventsRun`、`changesScheduleAsksPrevious`、`changesSameHeadSkips`、`changesMovedRuns`、`changesSkipNeedsSameHead`） | `SecurityWeekly.lean` の `changesOtherEventsRun`、`changesScheduleAsksPrevious`、`changes_observed_finishes`、`changesSameHeadSkips`、`changesSkipNeedsSameHead`、`runs_spec` |
| `workflow::weekly::checker_ms`、`explored_states`、`explore_ms`、`starts_checker` | どのログでも panic せず、読んだ範囲はログに収まる空でない ASCII の数字の並び（Quint の `veilReadsTheLastNumber` の一部。前後の文字列と、最後の一致であることは MBT と proptest で確かめる） | `SecurityWeekly.lean` の `veilReadsADigitRun`、`checker_ms_spec`、`explored_states_spec`、`explore_ms_spec`、`starts_checker_no_panic` |
| `workflow::weekly::Durations::of` | どの入力でも panic せず、合計は i64 に収まる限り終了 − 開始で、収まらないときだけ `None`。起動の行が無ければ構築と探索は `None`。あれば、3つとも収まるとき構築 + 探索 = 合計（Quint の `veilTotalIsEndMinusStart`、`veilNoMarkerUnknown`、`veilSplitSumsToTotal`） | `SecurityWeekly.lean` の `veilTotalIsEndMinusStart`、`veilNoMarkerUnknown`、`veilSplitSumsToTotal` |
| `license_checks::permits`、`LicenseCheck::required` | 許可するのは共通の許可か、開発用の依存で開発用の許可があるときだけ。検査を起動するのは、差分のどれかのパスが対象に当たるときだけ（Quint の `licensePermitsInvariant`、`licenseCheckInvariant` の一部。どの名前が対象かは単体試験、PBT、MBT で確かめる） | `NpmLicenses.lean` の `permits_iff`、`required_iff` |
| `license_checks::FileMode::of`、`TreeEntry::first_unsupported` | どのバイト列でも panic せず、通常のファイルは `100644` と `100755`、サブモジュールは `160000` にちょうど一致するときだけ。検査できない項目（サブモジュール、通常のファイルではない定義と許可一覧、ルートの検査で読めない定義）が木にあれば必ず位置を返し、返した位置の項目は必ず検査できない（Quint の `licenseDefinitionInvariant`） | `NpmLicenses.lean` の `file_mode_spec`、`fails_on_unsupported`、`reports_only_unsupported` |
| `workflow::quint_changes::QuintBaseSource::of`、`decide` | 任意の数の変更と `import` について panic せず、検査を絞るのは、`pull_request` か `merge_group` で、比べられる base があり、変更がモデルの範囲に収まり、`import` が順に並ぶときだけ。ほかはすべての検査を流す。循環する `import` は順に並ばない | `QuintChanges.lean` の `of_spec`、`decide_spec`、`otherEventsRunAll`、`noBaseRunsAll`、`unknownChangesRunAll`、`infrastructureRunsAll`、`unknownModelRunsAll`、`unknownImportsRunAll`、`narrowsOtherwise`、`cycle_is_not_in_order` |
| `workflow::quint_changes::mark_dependents` | 選ばれるのは、変わったモデルに `import` の反射推移閉包で届くモデルとちょうど一致する。反射性、推移性、単調性、冪等性、変更がなければ何も選ばないこと | `QuintChanges.lean` の `mark_dependents_spec`、`selectsExactlyDependents`、`changedModelsSelected`、`importersSelected`、`selectsOnlyDependents`、`noModelChangeSelectsNone`、`mark_dependents_monotone`、`mark_dependents_idempotent` |
| `workflow::quint_changes::PathKind::of` | どのパスでも panic せず、`.qnt` で終わるパスを「関係がない」に分類しない。どのパスを検査の依存とみなすかは単体試験と PBT で確かめる | `QuintChanges.lean` の `path_kind_no_panic`、`qntIsNeverUnrelated` |
| `workflow::main_failure_issue::decide` | 任意の長さの Issue の一覧について、panic せず、作成と追記と終了の条件が Quint の不変条件と一致する。閉じるのは、記録したすべての失敗がなくなったときだけで、同じ試行の同じ名前のジョブに失敗か時間切れがあれば、成功では何もしない。同じ実行の失敗が、Issue を閉じた後にもう一度届いても何もしない | `MainFailureIssue.lean` の `decide_spec`、`createsOnlyWithoutOpenIssue`、`commentsOnOpenIssue`、`touchesOnlyOpenAutomatedIssue`、`closesOnlyRecovered`、`recoveryCloses`、`sameAttemptFailureBlocksRecovery`、`ignoredRunsDoNothing`、`repeatedNotificationDoesNothing` |
| `workflow::main_failure_issue::all_failures_recovered` | 任意の長さの失敗の一覧について、panic せず、真になるのは、記録した失敗が1件以上あり、そのどれもがなくなった（新しいコミットか、同じコミットで後に終わった）ときだけ | `MainFailureIssue.lean` の `aggregatedRecoversIffAllRecover` |
| `workflow::main_failure_issue::validate_workflow_registry` | 任意の長さの一覧について、panic せず、受け入れるのは全件が分類済みのときだけ。拒否は、最初に不備のあるファイルをその種類で指す | `MainFailureIssue.lean` の `validate_spec`、`registryAcceptsOnlyClassified`、`registryNamesTheFault` |
| `req_trace::decide::decide_tag_site`、`decide_tag_target`、`decide_requirement_coverage`、`decide_section_coverage`、`decide_section_row_reason_ok`、`is_running_test` および各判定結果ヘルパ（`TagSiteVerdict::is_valid`、`TagTargetVerdict::covers`、`RequirementCoverageVerdict::is_defect`、`SectionHandling::requires_reason`、`SectionCoverageVerdict::is_defect`、`EarsReport::is_valid`） | 未知種別の拒否、`utest` の実行テスト・テストターゲット必須、タグ照合の欠落／版不一致／Needs 不一致の `DraftTarget` 優先、`Draft` 要求の非覆い免除、`Pending`／未出典 `Required` 節の欠陥判定、理由必須検査、条件付き／`ignore` テスト除外が Quint モデルと一致し、各ヘルパメソッドが仕様通り真偽を返す | `ReqTrace.lean` の `unknownArtifactAlwaysRejected`、`utestSiteRequiresRunningAndCompiled`、`tagSiteValidIffAllChecksPass`、`orphanedAndUnwantedTakePrecedenceOverDraft`、`draftTargetNeverCovers`、`tagTargetCoversIffApprovedMatchedNeeded`、`draftRequirementNeverUncovered`、`approvedNeededRequiresCoverage`、`pendingSectionAlwaysDefect`、`requiredSectionNeedsCitation`、`nonRequiredSectionNeedsReason`、`runningTestForbidsSkipAndConditional`、`tag_site_verdict_is_valid_spec`、`tag_target_verdict_covers_spec`、`req_cov_verdict_is_defect_spec`、`section_handling_requires_reason_spec`、`section_coverage_verdict_is_defect_spec`、`ears_report_is_valid_spec` |
| `req_trace` のバイト列パーサ・EARS 検査（`RequirementIdSpan::parse`、`TagSpan::parse`、`ArtifactKind::parse_bytes`／`is_syntax_valid`／`admits_path`、`EarsType::parse_bytes`、`SectionHandling::parse_bytes`、`is_valid_section_id`、`opens_as_ears`、`check_ears_statement`） | どのバイト列でも panic せず、`RequirementIdSpan::parse` は `name_start = 4` かつ入力境界内の非空範囲を返し、`TagSpan::parse` は `artifact`・`name` の両スライスが非空・順序整合・入力境界内であることを保証し、`check_ears_statement` は `ears = none` で書き出し不一致を起こさず句点数 ≠ 1 で `not_one_sentence = true` を返す | `ReqTrace.lean` の `equal_spec`、`matches_at_no_panic`、`ends_with_range_no_panic`、`artifact_kind_parse_bytes_no_panic`、`artifact_kind_is_syntax_valid_no_panic`、`artifact_kind_admits_path_no_panic`、`requirement_status_is_draft_value_no_panic`、`ears_type_parse_bytes_no_panic`、`section_handling_parse_bytes_no_panic`、`is_valid_section_id_no_panic`、`requirement_id_span_parse_range_spec`、`requirement_id_span_parse_spec`、`tag_span_parse_spec`、`opens_as_ears_no_panic`、`check_ears_statement_spec` |
| `home_path::exposes_home` | どのバイト列でも panic せず、行を見つけるのは、macOS、Linux、Windows のどれかのホームのパスがあり、その名前が一覧に無いときだけ（健全性と完全性。前提なし） | `HomePath.lean` の `exposes_home_iff` |
| `home_path::exposes_home` | 一覧に無い名前の `/Users/<user>`、`/home/<user>`、`<drive>:\Users\<user>`（`/` も同じ）は見つかる。前提は、直前が別のパスの続き（Windows では英数字）でないこと、名前が空でなく名前を終えるバイトを含まないこと、名前の直後で名前が終わること。前提の充足例は、3つの定理を具体的な行に適用した `found_premises_hold` | `HomePath.lean` の `macos_home_is_found`、`linux_home_is_found`、`windows_home_is_found` |
| `home_path::exposes_home` | 許可した名前のホームのパスしか無い行は通る。前提は、行のどの位置のホームのパスも許可した名前であること。`/home/runner` だけの行で、すべての位置についてこの前提が成り立つことを `runner_home_is_allowed` が、その行が通ることを `runner_line_passes` が示す | `HomePath.lean` の `allowed_names_pass` |
| `home_path::is_allowed_name` | 許可するのは、一覧の6つの名前とちょうど同じときだけ | `HomePath.lean` の `is_allowed_name_iff` |
| `package_cohesion::classify` | どのパスの並びでも panic しない。`src` の下の `.rs` を持たないルートがあれば、そのルートの欠けを返し、役割の一覧を返さない。無ければ、パスと同じ数の役割を返す | `PackageCohesion.lean` の `classify_spec`、`gapIsNeverAnEmptyResult`、`gapNamesTheFault`、`completeRootsAreClassified` |
| `package_cohesion::classify` | 付く役割は、入口、単体テスト、親、末端、対象外のうち、規則に合うちょうど1つ。`src` より上のディレクトリによらず、`mod.rs` と `tests.rs`、`*_tests.rs` は末端か親になる。前提が成り立つ例は、規則と前提を `every_role_occurs`、`similar_directory_keeps_a_leaf`、`complete_roots_satisfiable`、`gaps_satisfiable`、`depth_premises_satisfiable`、`ordinary_names_satisfiable` が、分類の実際の入力と結果を `sample_is_an_input`、`assigned_occurs` が示す。同じ入力で前提と結果がそろうことは、`mod.rs`、`tests.rs`、`ignored_tests.rs` の末端と親について `ordinary_names_are_assigned` が、`tools` だけが欠けた2種類のエラーについて `missing_root_is_returned` と `sourceless_root_is_returned` が示す。Quint の不変条件と同じ名前の定理は、この行と上の行を合わせて10 | `PackageCohesion.lean` の `exactlyOneRule`、`everyPathHasOneRole`、`outsideIffNotRustUnderSrc`、`entryIffDirectlyUnderSrc`、`unitTestIffTestSuffix`、`parentIffSameNamedDirectory`、`testsAndModAreNotExcluded`、`depthDoesNotMatter` |
| `package_cohesion::find_violations` | 前提 `Fits`（全パスのバイト長に 1 ずつ足した総和、つまり `git ls-tree -rz --name-only` の出力の長さが `usize` に収まる）のもとで、panic せずに終わる。`classify` が欠けを返せば同じ欠けを返し、返さなければ、直下の末端が 21 件以上のディレクトリと、`_` で分けた末端があり共有するファイルが 6 件以上の接頭辞を、漏れなく 1 回ずつ返す。所属は、数える対象を入力の順に 1 回ずつ拾った列と一致する。同じパスが 2 度無ければ、接頭辞の違反は件数だけで決まる（`six_files_include_a_tail`）。前提が要るのは、接頭辞の違反の数を抑えられるのがパスの数ではなくこの総和で、前提が無いと違反の列への追加があふれないことを示せないためである。全パスがメモリにあれば、前提は必ず成り立つ。ディレクトリだけを数えるループ（`find_violations_loop_spec`）に前提は無い | `PackageCohesionLimits.lean` の `find_violations_spec`、`directLeavesExact`、`directoryLimitExact`、`prefixMembersExact`、`prefixLimitExact` |
| `package_cohesion::find_violations` | 同じ入力で、前提 `Fits` と返却値がそろう 6 つの例。直下に 20 件と子ディレクトリに 1 件の合格、21 件の違反 1 件、接頭辞を共有する 5 件の合格（4 件と末端の `foo.rs`、5 件と `foobar.rs`）、5 件と親の `foo.rs` の違反、5 件と末端の `foo.rs` の違反（どちらも件数は 6）、`foo` と `foo_bar` の両方の違反を、この順に示す | `PackageCohesionLimits.lean` の `twenty_leaves_pass`、`twenty_one_leaves_fail`、`five_files_pass`、`parent_head_fails`、`leaf_head_fails`、`both_prefixes_fail` |
| `package_cohesion::find_violations` | `tools` だけが欠けた入力で、欠けのエラーが返る例。この例は `Fits` を示さない | `PackageCohesionLimits.lean` の `gap_is_returned` |
| `package_cohesion::CohesionViolation::directory`、`CohesionViolation::prefix`、`CohesionViolation::members`、`CohesionViolation::count` | ディレクトリ、接頭辞、所属をそのまま返し、件数は所属の数を返す | `PackageCohesionLimits.lean` の `getters_spec` |
| `quint_lean::decide::decide_definition_mode`、`is_invariant_definition`、`decide_let_binding`、`decide_var_access`、`decide_state_arg`、`decide_action_call`、`decide_tuple_arity`、`is_valid_tuple_item_index`、`decide_record_match`、`decide_itf_invariant` および各判定結果ヘルパ（`TranslationMode::is_action`、`ModeVerdict::is_accepted`、`LetBindingVerdict::is_supported`、`StateArgVerdict::is_allowed`、`ActionCallVerdict::is_allowed`、`TupleSupportVerdict::is_supported`、`RecordMatchVerdict::is_unique`、`ItfInvariantVerdict::emits_check`、`OpcodeCategory::is_supported`） | 共有 `action` 拒否、主モジュール `bool` 型 `val` の不変条件抽出、`action` 外の `nondet` 拒否、`Pure`/`Init` からの状態読み出し禁止、同一モード `action` 呼び出し制約、1 要素タプル非対応、1 始まりタプル添字範囲、構造的レコードの一意解決、ITF 欠損記録の非出力が Quint モデルと双方向（`↔`）に一致し、各ヘルパが仕様どおり真偽を返す | `QuintLean.lean` の `sharedActionRejected`、`invariantOnlyMainBoolVal`、`nondetAllowedOnlyInAction`、`pureAndInitCannotReadState`、`actionCallRequiresMatchingActionMode`、`singletonTupleUnsupported`、`recordUniqueIffSingleMatch`、`itfMissingRecorderNeverEmits`、`decide_var_access_spec`、`is_valid_tuple_item_index_spec`、`translation_mode_is_action_spec`、`mode_verdict_is_accepted_spec`、`let_binding_verdict_is_supported_spec`、`state_arg_verdict_is_allowed_spec`、`action_call_verdict_is_allowed_spec`、`tuple_support_verdict_is_supported_spec`、`record_match_verdict_is_unique_spec`、`itf_invariant_verdict_emits_check_spec`、`opcode_category_is_supported_spec` |
| `quint_lean` のバイト列分類・識別子・予約語・原子項判定（`bytes::equal`、`QualifierKind::parse_bytes`、`OpcodeCategory::classify_bytes`、`is_plain_ascii_ident`、`is_lean_keyword`、`needs_lean_quoting`、`is_generated_name`、`is_atomic_term`） | どのバイト列でも panic せず、`bytes::equal` はバイト列等価性（`↔`）を正確に判定する | `QuintLean.lean` の `equal_spec`、`qualifier_kind_parse_bytes_no_panic`、`opcode_category_classify_bytes_no_panic`、`is_plain_ascii_ident_no_panic`、`is_lean_keyword_no_panic`、`needs_lean_quoting_no_panic`、`is_generated_name_no_panic`、`is_atomic_term_no_panic` |

単位の表と識別子の規則（`IsStart`、`IsContinue`、`IsIdentifier`）、マージの判断の結果の語の表（`OutcomeOf`）とマージの前の条件（`PassesBeforeMerge`）とキューに入ったこと（`QueuedAfterEveryCheck`）、検査ゲートの結果の語の表（`GateOutcomeOf`）と検査の失敗（`CheckFailed`）とすべての検査が通ったこと（`EveryCheckPassed`）は Rust の表や関数を参照せず、証明のファイルに仕様の値として直接書いています。検査ゲートの3つは、`models/tooling/gate.qnt` の `decision`、`checkFailed`、`everyCheckPassed` を写したものです。Rust の側を壊すと証明が落ちるようにするためです。

証明が実装の誤りを捕まえることも確かめています。次のように1か所ずつ壊すと、`mise run verify-lean` はそれぞれの証明の検査で失敗しました（`NodeId` の4行は #18 の PR3、`merge_pr::decide` の行は #46、`gate` の行は #54、`workflow` の行は #83、`workflow::trivy` と `workflow::weekly` の行は #86、それ以外は PR2 で確認）。

| 壊し方 | 落ちた証明 |
| --- | --- |
| `total_attempts` を `u64::from(self.0 + 1)` にする（u32 で足す） | `MaxRetries.lean` の `total_attempts_spec` |
| `TimeUnit::millis` の `Minute` を `6_000` にする | `Timeout.lean` の `TimeUnit.millis_spec` |
| `millis_of` の `checked_mul` を `saturating_mul` にする | `Timeout.lean` の `TimeUnit.millis_of_spec` |
| `EdgeWeight` の `Ord` を、逆向きの手書きの実装に置き換える | `EdgeWeight.lean` の `cmp_spec` ほか |
| `is_identifier_start` の `b'A'..=b'Z'` を `b'B'..=b'Z'` にする | `NodeId.lean` の `is_identifier_start_spec` |
| `is_identifier_continue` に `b'-'` を足す | `NodeId.lean` の `is_identifier_continue_spec` |
| `check_identifier` のループの開始を `index = 2` にする（2文字目を見ない） | `NodeId.lean` の `check_identifier_spec` |
| `check_identifier` の先頭の検査に `is_identifier_continue` を使う | `NodeId.lean` の `is_identifier_start_spec`（`is_identifier_start` が使われなくなり生成されない）と `check_identifier_spec` |
| `merge_pr::decide` から未解決のスレッドの判定（`if threads.unresolved > 0`）を外す（#46） | `MergePr.lean` の `decide_success_spec` と `decide_merge_spec`（`↑threads.unresolved = 0` を示せない） |
| `gate::decide` の rust のゲートで、clippy の失敗を見ない（`Some(Run::Failed)` と `Some(Run::Passed)` の腕を `Some(_) => {}` の1つにまとめる）（#54） | `Gate.lean` の `decide_rust_failed` と `decide_rust_success`（`failedCheckNeverSucceeds` と `successNeedsEveryCheck` の補題） |
| `gate::StderrPlan::new` で、理由の行を `STDERR_LIMIT` を超えるときだけ切る（#54） | `Gate.lean` の `new_spec`（理由の行が 9,799 バイト以下であることを示せない） |
| `mutate_model::Verdict::rejected` の `&&` を `||` に緩める（#73） | `MutateModel.lean` の `rejected_spec`（`false.Matched`、`true.Passed`、`true.Unreadable`、`true.Differs` の 4 ケースで失敗） |
| `workflow::trigger::Value::truthy` で、空の文字列（`Text(0)`）も真にする（#83） | `Workflow.lean` の `truthy_spec`（`Text` の場合で `¬↑a = 0` を示せない） |
| `workflow::all_succeeded` で、Lean の結果を見ない（`succeeded(lean) \|\| succeeded(check)`）（#83） | `Workflow.lean` の `gatePassesOnlyWhenAllSucceed` |
| `workflow::trivy::Finding::counted` で、設定の誤りを Status に関係なく数える（#86） | `SecurityWeekly.lean` の `counted_spec` |
| `workflow::weekly::decide` で、前回の run が無い（空の）ときも Unchanged にする（#86） | `SecurityWeekly.lean` の `changesSameHeadSkips`、`changesSkipNeedsSameHead` |

## 導入方式の比較

| 方式 | 結果 |
| --- | --- |
| Aeneas のリリース（mise の GitHub バックエンド） | 採用しました。Charon と、Charon が要求する Rust の版の情報が同梱されています。取得は GitHub Actions で約10秒でした。macOS（Apple Silicon）と Linux（x86_64、aarch64）向けのリリースがあり、試したのは macOS と Linux x86_64 です。 |
| Nix（Aeneas の flake） | 固定したコミットを手元の macOS（Apple Silicon）でビルドでき、約10分（605秒）かかりました。Aeneas 用のバイナリキャッシュがないため、Charon（Rust）と Aeneas（OCaml）をソースからビルドします。 |
| ソースからのビルド（opam と `make`） | 試していません。OCaml 5 と opam の環境を別に用意する必要があり、リリースと Nix より手間がかかります。 |

mise の GitHub バックエンドは、Linux では同じリリースにある `lean-build-aeneas-*.tar.gz` を誤って選びます。そのため `asset_pattern = "aeneas-*.tar.gz"` を指定しています。

版を上げるときは、`mise.toml` の Aeneas の版と `verification/lean/lakefile.toml` の `rev` を、同じリリースのタグとコミットに揃えます。そのあと `verification/lean` で `lake update` を実行し、Aeneas の `backends/lean/lean-toolchain` に合わせて `lean-toolchain` と `mise.toml` の Lean の版を更新します。これらが揃っていなければ、`scripts/verify-lean.sh` が理由を出して止まります。

## CI

Actions の利用時間（非公開組織の Free プランでは月2000分）に収まるように、検査を2つに分けています。

### 変更提案ごとの検査（`ci.yml` の `Lean proofs`）

`main` への変更提案、マージキュー、`main` への push で毎回動き、`Fraktory CI Gate` の必須の検査に含まれます。ジョブの最初に、比較元（変更提案の base など）からの差分に次のファイルが含まれるかを調べます。含まれなければ、何もせずに成功します。

- `crates/fraktory-domain/src/`、`crates/fraktory-domain/Cargo.toml`、`crates/fraktory-dot/src/`、`crates/fraktory-dot/Cargo.toml`、`crates/fraktory-tool-decision/src/`、`crates/fraktory-tool-decision/Cargo.toml`（検証対象の crate。`tests/` は変換に関わらない）
- `verification/lean/`（証明、`lean-toolchain`、`lakefile.toml`、`lake-manifest.json`）
- `mise.toml`（Charon、Aeneas、Lean の版）
- `scripts/verify-lean.sh`、`.github/workflows/ci.yml`、`.github/workflows/main-pr-ci.yml`
- `models/`、`crates/quint-lean/`、`xtask/`、`.github/actions/quint-evaluator/`（Quint から Lean への翻訳。[quint-lean.md](quint-lean.md)）

変更の判定はトリガーの `paths` ではなくジョブの中で行います。トリガーで絞ると、スキップされたジョブが必須の検査を満たしたことになるためです。

含まれていれば、Quint と Aeneas から生成し直したファイルがコミット済みのものと一致するかを確かめてから、証明を検査し、最後に Quint の実行記録で翻訳を照合します（[quint-lean.md](quint-lean.md)）。時間を縮めるために次をキャッシュします。

| キャッシュ | キー | 内容 |
| --- | --- | --- |
| `verification/lean/.lake/packages`（mathlib 自身のビルド済みファイルを除く） | `lake-manifest.json` | 依存のソースと、Aeneas などの Lean ライブラリのビルド結果。依存の版が変わるまで使い回す |
| `~/.cache/mathlib` | `lake-manifest.json` | mathlib のビルド済みファイルのアーカイブ。`lake exe cache get` で展開する。展開後の約6GBを保存するより、復元が速い |
| `verification/lean/.lake/build` | `lake-manifest.json` とコミット（前方一致で直前のものを復元） | 証明のビルド結果。変わったモジュールとそれに依存するモジュールだけを Lake が再ビルドする |
| Charon が使う Rust の nightly | `mise.toml` | 道具。Aeneas と Lean は mise が毎回取得する（キャッシュから復元しても速くならなかった） |

`.lake` は展開後に約8GBになり、標準のランナーの空き（約14GB）では足りません。使わない Android SDK と .NET を消して空きを作ります。消すのに約1分かかるので、場所をとらない生成と差分検査を先に済ませ、その間に進めます。

`actions/cache` の `!` で始まる除外パターンでは mathlib の展開済みのファイルを除けなかったため、依存のキャッシュは `actions/cache/restore` と `actions/cache/save` に分け、保存の直前に展開済みのファイルを消しています。

### 週1回の検査（`verification-weekly.yml`）

毎週日曜の 17:41（UTC）に動きます。前回の schedule の実行から `main` が進んでいなければ何もしません。手動（workflow_dispatch）でも実行でき、そのときは必須の CI もあわせて動かします。

- `models/attractor/value_rules.qnt`（参照先の `models/attractor/types.qnt` を含む）の `valueRulesInvariant` を、Veil のコンパイル済みモデル検査器（`--backend veil`、`#model_check compiled`、Lean `v4.35.0`・mathlib なし）で到達する状態の範囲を残らずたどって検査する（非必須ジョブ）。信頼の前提は Quint のパーサと型検査、Veil の取り込み、Veil のモデル検査器の実装、Lean のコンパイラと実行時であり、Lean のカーネルが検査した証明ではない。Actions のキャッシュは保持7日・上限10GBのため、週1回の schedule では空のキャッシュから組み立てるのが通常の経路になる。
- 種をランダムにしたモデルベーステスト（200本の操作列）を実行し、使った種をログに出す。種は `QUINT_SEED` で固定して再現できる。
- キャッシュを使わずに、Lean のファイルを生成し直して比べ、Aeneas の Lean ライブラリもソースからビルドして証明を検査する。

schedule の実行が失敗したときは、issue を立てます。この job だけに `issues: write` の権限を与えています。

## 適用範囲の制約

固定した版で実際に試して分かったことは次のとおりです。

- イテレーターの連鎖（`xs.iter().copied().sum()`）は、Aeneas の内部エラーで変換が止まります。
- `&dyn Fn` の呼び出しは変換できず、その関数は中身のない宣言（axiom）になります。
- `Option` に対する `?` は変換できますが、標準ライブラリの `Try` の実装が axiom として残ります。その関数について証明するには、Lean 側で `Try` のモデルを用意する必要があります。
- `#[derive(Debug)]` は変換できます（`fmt` の呼び出しは Aeneas のモデルを使います）。
- `fraktory-domain` の crate 全体を変換すると、Aeneas の変換は通りますが、生成物が Lean でビルドできません。`NonZeroU64` の `ZeroablePrimitive` が未定義になり、`Timeout` の関数に universe level の未解決の変数が残ります。そのため Charon の `--start-from` で証明の対象に絞っています。
- `--start-from` の trait の impl は、パスの先頭に置く必要があり、trait の型引数（`PartialOrd<EdgeWeight>`）は指定できません。`Ord` の impl を起点にすると、上位の trait の `PartialOrd` も辿られます。
- `NonZeroU64::new` と `NonZeroU64::get`、`str::as_bytes`、`u8::is_ascii_digit`、`i64::checked_sub_unsigned`、`String` の `From<&str>` は axiom になります。axiom を含む生成物には、Aeneas が `noncomputable section` を付けます。
- `&str` を `chars()` で1文字ずつ見る書き方は変換できますが、`str::chars`、`char::is_ascii_alphabetic`、`char::is_ascii_alphanumeric` が axiom になり、規則について証明できません（#18 の PR3 の設計の工程で試行）。`NodeId` の検査は、バイト列を添字の `while` で見て、範囲のパターンの `matches!`（`b'A'..=b'Z' | ...`）で判定します。範囲のパターンは `if` の連鎖と `match` に変換され、axiom になりません。
- 配列の `==`（`[u8; 20]` の比較）は標準ライブラリの trait の実装を呼ぶので使わず、添字の `while` で1バイトずつ比べます（`CommitId::same`）。固定長の配列の添字は `Array.index_usize` になり、axiom になりません。
- `if !cond { match … }` の後に続く処理は、Aeneas が `if` の両方の枝に複製します（`decide` の、番号を渡したときと渡さないときの枝）。生成物は長くなりますが、証明は場合分けの数が増えるだけです。
- `match` の分岐ごとに別の借用（スライスの切れ端）を返して合流させる書き方は、`Could not match the contexts` で変換が止まります。分岐では長さなどの値だけを決め、切り分けは1か所で行います。
- スライスの定数（`const RS: &[u8] = b".rs";`）を、ループを持つ関数の中で読むと、Aeneas が `Joining region abstractions containing shared loans whose shared value contains borrows is not supported yet` か、`InterpBorrows.ml` の `Unreachable` で止まります（#54）。定数はループを持たない小さな関数の中だけで読み、ループのある関数はその関数を呼びます（`gate::target_rule` の `production_rust`、`gate::translate_dir` の `dir_start`）。
- ループの中で、借用のスライス（`&[&[u8]]`）の要素を読むと、Aeneas が `Found a case of unsupported nested borrows` で止まります（#285）。要素をバイト列を所有する型（`package_cohesion::TrackedPath`）にし、そのスライスを渡します。
- 関数の引数の名前が crate の最上位のモジュールの名前と同じ（`gate` モジュールの関数の引数 `gate`）だと、生成物の `match` で `gate.gate_kind.GateKind.Red` が引数のフィールドの参照と解釈され、Lean でビルドできません（#54）。引数の名前を変えます（`decide` の `kind`）。
- derive した `Ord`（i64 の newtype）の `cmp` は、Aeneas のライブラリの `core.cmp.impls.OrdI64.cmp`（`compare x.val y.val`）を呼ぶ定義になり、そのまま証明できます。`u64::from(u32)` は `FromU64U32.from` になり、値の補題 `from_val_eq` があります。

Aeneas の lakefile は、環境変数 `CI` があると `AeneasMeta` を共有ライブラリにしません。Aeneas のリリースのビルド済みファイルは `CI` なしで作られているため、`CI` があると各モジュールの trace の入力（`import dynlibs`）が食い違い、Lake が Aeneas の Lean ライブラリをソースからビルドし直します（GitHub Actions で約6分）。そのため `scripts/verify-lean.sh` は `CI` を外して Lake を実行します。

Aeneas の README は、次を現時点の制約として挙げています。

- `unsafe` なコードと並行処理は扱えません。
- 入れ子のループの内側からの `return` と、外側のループへの `break` や `continue` は扱えません。
- ジェネリックな型を可変参照で具体化すること（`fn id<T>(x: T) -> T` を `&mut` で呼ぶなど）は扱えません。

標準ライブラリや外部の crate の関数のうち、Aeneas がモデルを持たないものは axiom になります。証明がそれらに依存する場合は、Lean 側でモデルを書く必要があります。

## 「検査」と「証明」の書き分けと `Lean 対象外` の規則

- **検査（モデル検査・MBT・PBT）**: `quint verify --backend veil` の `#model_check compiled` は有限モデルの全到達状態をたどる網羅検査であり、Lean カーネルによる証明ではありません。Apalache（`--max-steps` / `--inductive-invariant`）も SMT ソルバを信頼する検査です。
- **証明（Lean カーネル証明）**: Charon＋Aeneas＋`lake build --wfail` による Rust 実装の証明、`crates/quint-lean`＋`#check_quint_proofs` による Quint 仕様の証明、および Veil `--proofs`（`--trust-smt` なし）が Lean 4 カーネルの検査した証明です。
- **`Lean 対象外` の厳格 4 類と allowlist**: PR 本文・コミットで自己申告できるのは `concurrency-async`・`ffi-unsafe-io`・`ci-docs-non-decider`・`thin-delegation-only` の 4 類のみ（書式: `Lean 対象外: <分類> | \`<file:line>\` | <理由> | 代替検証: \`<パス>\``）です。ローカル実行時はコミットメッセージのほか `PR_BODY_FILE=<ファイル>` または `cargo xtask formal-evidence --pr-body-file <ファイル>` で PR 本文を渡せます。`aeneas-unsupported` の自己申告は拒否し、真のツールチェーン制約が出た場合のみ [lean-allowlist.tsv](lean-allowlist.tsv) で追跡 issue と代替検証を明示して管理します（`#112` の全段完了により、現在の [lean-allowlist.tsv](lean-allowlist.tsv) のデータ行は 0 件です）。
