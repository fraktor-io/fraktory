# Git のフック（pre-push と commit-msg）

`.githooks/pre-push` は `main` への直接 push を、`.githooks/commit-msg` は決まりに合わないコミットを止めます。

## main への直接 push を止める理由

fraktory の `main` ブランチは、GitHub のルールセット（ID `28901583`、定義は [docs/github/main-ruleset.json](github/main-ruleset.json)）で保護しています。ルールセットは `main` への直接 push、force push、ブランチ削除を禁止し、すべての変更を PR とマージキュー（rebase）経由に制限します。

GitHub 側で直接 push を止められるようになったあとも、`.githooks/pre-push` は残しています。手元でネットワークへ出る前に誤った push を即座に止められること、`--dry-run` や `git push --all`、ルールセットを持たないフォーク先リモートへの誤った push も防げること、維持のコストが小さいことが理由です。PR のマージは `gh pr merge` やマージキュー経由で GitHub の API を通すため、このフックの影響を受けません。

## 止めるものと通すもの

`.githooks/pre-push` は、push 先の ref が `refs/heads/main` のときに push を止めます。リモートの名前は問いません。

- 止める: `git push origin main`、`git push origin HEAD:main`、`git push --force origin main`、`git push origin +HEAD:main`、`git push origin :main`（削除）、`git push --all origin`、upstream が `main` のブランチでの `git push`。`--dry-run` を付けても止まります。
- 通す: 作業ブランチ、`main-foo` や `feature/main` のように名前に main を含むだけのブランチ、タグ、作業ブランチの削除。

## 有効にする

クローンごとに一度、リポジトリのルートで次を実行します。

```sh
mise trust
mise run install-hooks
```

`install-hooks` は2つのフックを共有の hooks ディレクトリ（`git rev-parse --git-common-dir` の下の `hooks`）に写します。このディレクトリはクローンのすべての git worktree から使われるので、あとから作った worktree や、`.githooks` が入る前のブランチの worktree でも効きます。

`core.hooksPath=.githooks` を設定する方法は採りませんでした。設定は worktree の間で共有されますが、相対パスは worktree ごとのチェックアウトから探すため、`.githooks` の無いブランチの worktree では main への push が通ってしまいました。そのため `core.hooksPath` が設定されていると、`install-hooks` は何も入れずに止まります。

写したフックはリポジトリの `.githooks/` と自動では揃いません。`.githooks/` のフックが変わったら、もう一度 `mise run install-hooks` を実行します。`mise run check`（`cargo xtask check`）は実行前に、Git が参照する `pre-push` と `commit-msg` の両方について存在・所有者の実行権限・`.githooks/` との内容一致を確かめます。

## 意図して main に push する

環境変数 `FRAKTORY_ALLOW_PUSH_TO_MAIN=1` を付けると、フックは何も止めません。

```sh
FRAKTORY_ALLOW_PUSH_TO_MAIN=1 git push origin main
```

`git push --no-verify` でも pre-push フックを飛ばせます。ただし `origin`（`fraktor-io/fraktory`）の `main` はルールセットで直接 push が禁止されており、バイパス権限も設定していないため、フックを飛ばしても GitHub 側で拒否されます。これらの指定が効くのは、ルールセットを持たないフォークや一時リモートに対して push するときだけです。

## コミットの文を検査する（commit-msg）

決まりは [AGENTS.md](../AGENTS.md) の「コミットと PR の題名」にあります。`.githooks/commit-msg` は `cargo xtask commit-msg` を呼び、合わない行と理由を示してコミットを止めます。CI の `Rust checks` の `Commit messages` は、PR とマージキューの中のコミットを `cargo xtask check-commits <base> <head>` で1つずつ検査します。件名と本文の行別判定（`subject_fault`・`body_fault`）は両者で共通の `crates/fraktory-tool-decision::commit_message` を使い、`git commit -v` の差分除外（`checked_message_len`）はローカルフック側（`run_hook`）だけが呼び出します。いずれも PBT と Lean 4 の証明で守ります。

- Git の `commit-msg` フックはメッセージファイルのパスだけを受け取り、CLI の `-m` / `-F` / `--cleanup=<mode>` 指定を観測できません。そのためフックは任意の `#` 行を除去せず Fail-Closed で検査し、`git commit -v` / `-vv` で `core.commentString` / `core.commentChar`（`auto` の候補 1 文字を含む）に完全一致する scissors 行と 0 行以上の案内コメントの直後に続く実差分ヘッダ（`diff --git <path1> <path2>`、`diff --cc `、`diff --combined ` と直後の Git diff メタ行、`diff.mnemonicPrefix`・`diff.noprefix`・引用符付きパスを含む、および `Submodule <path> <old>..<new>:` と直後のログ・差分行）以降だけを除外します（scissors 行と案内コメントおよびステータスコメント自体は検査対象に残ります）。なお、本文だけで本物の `diff --git` 差分ヘッダ＋メタ行や `Submodule` ヘッダと同形の入力を完全には識別できない限界があります。
- エディタでコミット文を書くときは英語ロケール（`LC_ALL=C` 等）と英語コメントを使ってください。日本語の `#` コメント行が残るとフックが止めます。
- マージコミットは見ません。rebase でマージすると `main` に残らないためです。
- `git revert` と `git commit --fixup` の既定の件名は、Conventional Commits の形ではないので止まります。revert は `revert: <説明>` に書き直します。あとで `git rebase --autosquash` でまとめるコミットは `git commit --no-verify --fixup <SHA>` で作ります。まとめないまま PR に残すと CI で落ちます。
- 共有のフックは、この決まりが入る前のブランチの worktree でも動きます。チェックアウトに `.githooks/commit-msg` が無ければ、検査せずに通します。
- フックは xtask を `target/commit-msg` にビルドしてから動かします。ビルドできなければ止まります。

## フックを確かめる

```sh
mise run test-hooks
```

一時的なリポジトリで実際に push とコミットをし、止めるべきものが止まり、通すべきものが通ることを確かめます。GitHub Actions の CI でも同じスクリプトを実行します。
