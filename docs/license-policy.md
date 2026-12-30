# 依存とコード断片のライセンス方針

fraktory のライセンスは `MIT OR Apache-2.0` です。この条件で配布できるように、Rust と npm の依存、外部から取り込むコード断片を検査します。

## 入れてはいけないコード

次のコードは、取り込むことも、読みながら写すことも禁止します。

- GPL・AGPL・LGPL のコード。強いコピーレフトも弱いコピーレフトも含みます。
- [Business Source License 1.1（BUSL-1.1）](https://spdx.org/licenses/BUSL-1.1.html) のコード。ソースを読めても本番利用などに制限があり、その制限を外して fraktory の条件で配れないためです。`SSPL-1.0` や `Elastic-2.0` など、利用を制限するライセンスも同じ扱いです。[Boost Software License（BSL-1.0）](https://spdx.org/licenses/BSL-1.0.html) は別のライセンスです。依存として使うには許可一覧への登録が必要です。
- ライセンスが分からないコード、出所が分からないコード。

対象は Rust と npm の依存だけではありません。次のものにも同じ方針を当てます。

- ほかのリポジトリ、記事、質問サイトから持ってくるコード断片
- 禁止したコードの実装を読みながら、構造やアルゴリズムを移した実装
- AI やコード生成器が出したコード。出力が禁止したコードの写しになっていないかは、取り込む人が確かめます
- スクリプト、CI のワークフロー、検証のツール、テストのコード

依存が `MIT OR Apache-2.0 OR LGPL-2.1-or-later` のようにライセンスを選べるときは、許可しているライセンスを選べる場合に限って使えます。

外部のコードを写して置くときは、`third_party/` に版と出典とライセンスを添えて置きます（例は [third_party/attractor/README.md](../third_party/attractor/README.md)）。

検査で落ちた依存やコードを、自分の判断で許可に足してはいけません。`deny.toml` の `allow` と `exceptions`、`npm-licenses.toml` の許可一覧、`scanoss.json` の除外は、オーナーの判断を仰いでから変えます。まず、その依存を外せないか、別のクレートに替えられないかを調べます。

## Rust の依存を cargo-deny で見る

設定は [deny.toml](../deny.toml) にあります。cargo-deny の版は `mise.toml` のタスクで 0.20.2 に固定しています。

| 検査 | 見るもの | 設定 |
| --- | --- | --- |
| `licenses` | 依存のライセンス。`allow` に並べたパーミッシブなライセンスだけを通し、ほかはすべて拒否する。dev 依存も見る（`include-dev = true`） | `[licenses]` |
| `advisories` | RustSec の advisory DB にある既知の脆弱性と、取り下げられた版（yanked） | `[advisories]` |
| `bans` | 版を `*` で受ける依存。同じクレートの複数の版は警告 | `[bans]` |
| `sources` | crates.io 以外のレジストリと、git の依存 | `[sources]` |

cargo-deny は既定では dev 依存のライセンスを見ません。fraktory の外部の依存はほとんどが dev 依存なので、`include-dev = true` を外すと検査が空になります。

### 今ある例外

| クレート | ライセンス | 許している理由 |
| --- | --- | --- |
| `colored` 3.1.1 | MPL-2.0 | `quint-connect` が連れてくる dev 依存で、改変せずに使う。MPL-2.0 はファイル単位のコピーレフトなので、改変しない依存として使う限り fraktory のコードに及ばない（オーナーの決定、2026-12-13、#175） |

MPL-2.0 は `allow` に入れていません。`exceptions` でこの版だけを許しているので、`colored` の版が変わるか、ほかのクレートが MPL-2.0 を連れてくると、検査は落ちます。そのときは判断し直します。

### 手元で流す

```sh
# ネットワークを使わない3種（licenses・bans・sources）
mise run deny-offline

# advisories も含めた全部と、BUSL-1.1 の見本の拒否（deny-fixture）。advisory DB を ~/.cargo/advisory-dbs に取得する
mise run deny
```

どちらも依存をビルドしない軽い検査なので、手元でそのまま流せます（`mise run deny` は見本の検査のために `xtask` だけをビルドします）。`advisories` の結果は advisory DB の中身で変わります。結果を報告するときは、DB を取得した日時を添えます。

### 落ちたとき

- `licenses` で落ちたら、出力の依存の木で、どのクレートがそのライセンスを連れてきたかを見ます。外すか替えるかを先に検討し、残すしかないときはオーナーの判断を仰ぎます。
- `advisories` で落ちたら、出力の `Solution` に従って依存を上げます。上げられないときは、理由を添えて `[advisories]` の `ignore` に足します。

## npm の依存を調べる

検査に使うのはルートの lock に申告された `license` と `dev` です。配布物の中身や取得元、ハッシュとの照合はしません。

`mise run npm-licenses` は `package-lock.json` の `packages` を読み、空キーのプロジェクト自身を除いた全件を検査します。`lockfileVersion` は整数の 2 か 3 だけを受け付けます。1 は依存を `packages` に書かない形式で、検査が空になるためです。入れ子の依存も対象です。ライセンスの記載がない場合や SPDX 式を解析できない場合は拒否します。括弧と演算の優先順位に従い、`OR` はどちらかを選べれば、`AND` は両方を許可していれば通します。

基本の一覧は Rust と同じ [deny.toml](../deny.toml) の `licenses.allow` です。Rust のクレートごとの例外は引き継ぎません。[npm-licenses.toml](../npm-licenses.toml) で [0BSD](https://spdx.org/licenses/0BSD.html)（tslib）と [BlueOak-1.0.0](https://spdx.org/licenses/BlueOak-1.0.0.html)（tar）を追加で許可します。開発用の検査ツールが使う依存を維持するための許可で、`dev` が真偽値の `true` の項目に限ります。通常の依存と Rust のクレートには適用しません（#207）。

## コード断片を SCANOSS で見る

cargo-deny が見るのは、依存のマニフェストに書かれたライセンスです。ソースのファイルに写されたコード断片は見つけられません。そこを SCANOSS で補います。SCANOSS は、ファイルと断片の指紋を、公開の知識ベース OSSKB にある既知の OSS と突き合わせます。

SCANOSS は、外部（公開の OSSKB）への送信です。CI には入れていません。ワークフロー（`scanoss.yml`）の手動の起動も、手元の `scanoss-py` も、メンテナが指示したときだけ流します。担当の判断では流しません（オーナーの決定、2026-12-13、#178）。

### 送るもの

送るのは指紋のファイル（WFP）で、ソースの本文は送りません。WFP には次のものが入ります。

- ファイルごとの MD5、大きさ、リポジトリの中の相対パス
- 行の範囲ごとの断片のハッシュ

`scanoss-py` に `--obfuscate` を付けると、相対パスを伏せて送れます。GitHub Actions の `scanoss/gha-code-scan` にはこの指定がなく、相対パスも送ります。

### 手元で流す

次の手順は、メンテナが指示したときだけ流します。大きなコードを足したときや、外部の仕様から実装を起こしたときに確かめたい場合も、自分の判断では流さず、先に指示を仰ぎます。外部へ送るので、`mise run check` には入れていません。

```sh
# 1. 見たい変更をコミットしてから、コミット済みのファイルだけを一時ディレクトリに写す
#    （target や .lake を送らないため。コミットしていない変更は写らない）
work="$(mktemp -d)"
git archive HEAD | tar -x -C "$work"

# 2. スキャンする。uvx が scanoss-py を使い捨ての環境に入れる
uvx --from scanoss==1.52.1 scanoss-py scan "$work" --obfuscate --all-hidden \
  --apiurl https://api.osskb.org/scan/direct --output "$work/scanoss-result.json"

# 3. コピーレフトか利用制限のあるライセンスに当たるコンポーネントを一覧にする（あれば終了コード 2、なければ 0）
uvx --from scanoss==1.52.1 scanoss-py inspect copyleft --include BUSL-1.1,SSPL-1.0,Elastic-2.0 --input "$work/scanoss-result.json"

# 4. 一致をすべて一覧にする（ファイル、一致の種類、相手のコンポーネント、ライセンス。1 ファイルに複数の一致がありうる）
jq -r 'to_entries[] | .key as $file | .value[] | select(.id != "none")
  | [$file, .id, .component, ((.licenses // []) | map(.name) | join(","))] | @tsv' \
  "$work/scanoss-result.json"

# 5. 一致を確かめ終えたら片付ける
rm -rf "$work"
```

`inspect copyleft` は既定でコンポーネントの申告（`component_declared`）とライセンスファイル（`license_file`）を見ます。ファイルの見出しや SPDX タグ、ScanCode の結果だけにあるライセンスは拾いません。

`inspect copyleft` が出すのはコンポーネントの一覧で、どのファイルが一致したかは出しません。ファイルは `scanoss-result.json` にあるので、確かめ終えるまで消さないでください。

`scanoss==1.52.1` は、`scanoss/gha-code-scan` v1.7.0 が使うコンテナ（`ghcr.io/scanoss/scanoss-py:v1.52.1`）と同じ版です。

### 見ないファイル

`scanoss-py` は、`.yml`・`.md`・`.json`・`.toml` などコードでない拡張子のファイルと、名前が `.` で始まるファイルやフォルダを既定で飛ばします。手元の手順は `--all-hidden` を付けて `.githooks/` のスクリプトも見ます。GitHub Actions の `scanoss/gha-code-scan` にはこの指定がないので、ワークフローは `.` で始まるフォルダを見ません。ワークフローの YAML と文書は、どちらでも見ません。これらに外部のコードを写していないかは、レビューで確かめます。

公開の OSSKB は API キーが要らない代わりに、混雑すると `504`（`OSSKB is at capacity`）を返します。そのときは時間を置いて流し直します。

### 一致が出たとき

1. 一致したファイルと、相手のコンポーネントとライセンスを確かめます。
2. 実際に写したコードなら、取り除いて自分で書き直します。
3. 独自に書いたコードが偶然一致した誤検知なら、根拠（出所、書いた経緯）を PR か issue に残し、オーナーの判断を仰いでから、そのファイルだけを `scanoss.json` に登録します。ディレクトリをまるごと外すことはしません。

`scanoss.json` は、誤検知が実際に出るまで置きません。

## ワークフローの起動

`Main PR CI` の `Rust checks` で、PR はテストマージの比較元、マージキューはグループの base から HEAD までの差分を調べます。`Cargo.toml`・`Cargo.lock` なら Rust、`package.json`・`package-lock.json`・`npm-shrinkwrap.json`・`npm-licenses.toml` と、ほかの npm クライアントの lock（`yarn.lock`・`pnpm-lock.yaml`・`bun.lock`・`deno.lock`）なら npm、`deny.toml` とルートの `.gitmodules` なら両方を検査します。対象が変わっていないときだけ検査を省きます。差分の取得失敗、検査の失敗や中断、結果の欠落は `Fraktory CI Gate` を通しません。

検査が必要なときは、変更の有無を問わずリポジトリ全体の定義を確認します。読むのはルートの Cargo ワークスペースとルートの `package-lock.json` です。下位の `Cargo.toml` はワークスペースのメンバーだけを認めます。下位の `Cargo.lock`・`package.json`・`package-lock.json` と、どの階層の `npm-shrinkwrap.json` も、検査対象を広げるまでは拒否します。`yarn.lock`・`pnpm-lock.yaml`・`bun.lock`・`deno.lock` も、どの階層にあっても拒否します。

次の 2 つは、git のモードを見て拒否します。

- 通常のファイルではない定義と許可一覧。`Cargo.toml` などの定義や、ルートの `deny.toml`・`npm-licenses.toml` をシンボリックリンクにすると、リンク先だけの変更では差分に定義のパスが現れず、検査が起動しません。そのため、リンクにした時点で拒否します。
- サブモジュール。`git ls-files` は中のファイルを返さないので、中の依存を検査できません。`.gitmodules` を伴わずに gitlink だけを足した変更では検査が起動せず、次に検査が起動したときに拒否します。

mise が導入する道具自体の依存は調べません。

検査の実装（`xtask/src/npm_licenses.rs`、`xtask/src/ci.rs`、`crates/fraktory-tool-decision/src/license_checks.rs` と `license_checks/`）、検査のコマンドを定める `mise.toml`、`cargo xtask` の別名を定める `.cargo/config.toml` だけを変える PR は、依存の検査を起動しません。検査を弱める変更でも必須の検査は通るので、レビューで次を確かめます。

- 許可の条件、対象のファイル名、終了コードの扱いが緩んでいないこと。
- `cargo deny` の `--workspace` と `--locked` が残っていること。
- 必要なら `mise run deny-licenses` と `mise run npm-licenses` を手元で流し、成功すること。

例えば、許可一覧を狭める PR と、そのライセンスの依存を足す PR が単独で通っても、両方を含む状態では違反になります。キューでも同じ判断を行い、組み合わせた結果を検査します。

| ワークフロー | PR で起動する変更 | 定期実行 | 手動 |
| --- | --- | --- | --- |
| `cargo-deny.yml`（`Cargo Deny`） | `**/Cargo.toml`、`Cargo.lock`、`deny.toml`、ワークフロー自身 | 毎日 05:47 JST | `workflow_dispatch` |
| `scanoss.yml`（`SCANOSS`） | なし | なし | `workflow_dispatch`（指示があるときだけ） |

`Cargo Deny` は PR では `mise run deny-other` でライセンス以外の検査を行います。定期・手動の実行では `mise run deny` でライセンスも検査し、`BUSL-1.1` の見本の crate を拒否すること（`cargo xtask deny-fixture`）も確かめます。

`SCANOSS` は `scanoss/gha-code-scan` の `policies: copyleft` に `licenses.copyleft.include: BUSL-1.1,SSPL-1.0,Elastic-2.0` を指定します。既定の対象にこの 3 件を加え、同じ JSON を通信なしで再検査します。違反を検出すると終了コード 2 でジョブが止まります。定期の実行と PR での実行は、オーナーの決定で入れていません（2026-12-13、#178）。手動の起動も外部（公開の OSSKB）への送信なので、メンテナが指示したときだけ流し、担当の判断では流しません。指示があったら、ブランチを指定して起動します。

```sh
gh workflow run scanoss.yml -R fraktor-io/fraktory --ref <ブランチ>
```
