# fraktory

## DOT ファイルを端末で確認する

`fraktory inspect <path>` で DOT ファイルを読み、パイプラインの構造を検証します。リポジトリのルートで次のコマンドを実行してください。

```sh
cargo run -p fraktory-cli -- inspect demos/dot/three_node.dot
```

標準出力にはファイルに書いた順に、1 行に 1 つずつ node の識別子と handler が並びます。`outgoing=[...]` はその node から出るすべての辺をファイル順に示します。行き先の後ろの引用符は辺のラベルです。

```text
start handler=start outgoing=[work]
work handler=codergen outgoing=[exit "Done"]
exit handler=exit outgoing=[]
```

| 終了コード | 意味 |
| --- | --- |
| 0 | 検証と表示に成功しました。 |
| 1 | ファイルの入出力、DOT の解析、構造の検証のいずれかに失敗しました。標準エラー出力に理由を表示します。 |
| 2 | コマンド名か引数が誤っています。標準エラー出力に使い方を表示します。 |

開始 node がない場合も試せます。次の例では標準エラー出力に `start_node` と理由が表示され、終了コードは 1 です。

```sh
cargo run -p fraktory-cli -- inspect demos/dot/missing_start.dot
```

### 実例の期待出力を確かめる

`syn-check` の `module-examples` 規則で `crates/*/examples/` は使えないため、実例はルートの [demos/dot/](demos/dot/) に置いています。`cargo test -p fraktory-cli` は実際のコマンドの標準出力、標準エラー出力、終了コードを、同じ名前の `.stdout`、`.stderr`、`.exit` と照合します。

表示を変更したら、上のコマンドを `cargo run --quiet` で実行し、両方の出力と直後の `echo $?` で終了コードを確認します。意図した変更だけを期待出力ファイルに反映し、`git diff -- demos/dot/` と `cargo test -p fraktory-cli` で確かめてください。

## 設計文書

- [docs/hypothesis-canvas.md](docs/hypothesis-canvas.md): `fraktory` 仮説キャンバス（v0.2、プロダクト全体の課題・提案価値・実現手段・評価指標の仮説シート）
- [docs/design/attractor-graph.md](docs/design/attractor-graph.md): `fraktory-domain` の `Graph`・`Node`・`Edge`・`Pipeline` の設計（実装済み）
- [docs/design/attractor-dot.md](docs/design/attractor-dot.md): `fraktory-dot` の最小 DOT 構文読み取りの設計（実装済み）
- [docs/design/workflow-graph-concept.md](docs/design/workflow-graph-concept.md): 型付きグラフ正本と正規化 JSON によるワークフロー定義の将来構想メモ（未実装）

## ライセンス

fraktory は MIT ライセンスと Apache License 2.0 のデュアルライセンスです（SPDX 式は `MIT OR Apache-2.0`）。利用者はどちらか一方を選んで、その条件に従って使えます。

- MIT ライセンス: [LICENSE-MIT](LICENSE-MIT)
- Apache License 2.0: [LICENSE-APACHE](LICENSE-APACHE)
