#!/usr/bin/env bash
# TAKT の workflow fraktory-merge のマージ工程。PR をマージする。Attractor の tool Node にあたる。
#
#   scripts/takt/merge-pr.sh [--dry-run] [<PR 番号>]
#
# PR 番号を渡さなければ、今のブランチの PR を、その HEAD が手元の HEAD と一致するときだけマージする（TAKT はこちら）。
# PR 番号を渡すと、ブランチ名や手元の HEAD に関係なくその PR を読み、読んだ PR の HEAD に固定してマージする。
#
# 標準出力には Outcome（SUCCESS、PARTIAL_SUCCESS、RETRY、FAIL）の1語だけを改行なしで書き、理由は標準エラーに書く。
#   SUCCESS          マージした（MERGED を確かめた）
#   PARTIAL_SUCCESS  自動マージを設定したか、マージキューに入れた（すでにキューにあった）。マージはまだ終わっていない
#   RETRY            必須のチェックがまだ終わっていないか、まだ無い。Codex が今の HEAD のレビューを終えていない（時間では
#                    打ち切らない）。CodeRabbit が今の HEAD のレビューを終えておらず、まだ 15 分待っていない
#   FAIL             PR を読めない、必須のチェックが通っていない、未解決のレビュースレッドがある、
#                    HEAD が食い違う、CodeRabbit のレビューを飛ばすことを PR に残せない、
#                    マージかマージキューへの投入を拒否された
# CodeRabbit のレビューは、チェックが success のときだけ終わったと数える。15 分待っても終わらなければ、マージの直前に、
# 飛ばすことと理由を PR にコメントしてから進む（同じ HEAD には1回だけ）。@coderabbitai review は投稿しない。
# --dry-run はスレッドの確認までを行ってマージの前で止まり、確認の結果だけを返す。PR には何も書かない。引数の誤りは
# Outcome を書かずに終了コード 2 で止まる。
#
# 判断は crates/fraktory-tool-decision の merge_pr::decide に、GitHub を読んで動かす部分は xtask の merge-pr に
# ある。このファイルは xtask の merge-pr を動かすだけの入口で、上の引数、出力、終了コードの約束を保つ。
# 組み方は docs/tooling.md にある。
#
# base にマージキューがあれば、GraphQL の enqueuePullRequest で HEAD を固定してキューに入れ、gh pr merge は使わない。
# キューのある base では gh pr merge は自動マージを頼み、GitHub が PR をマージできないと見ると、自動マージが
# 付いたままキューに入らずに残るため（#65）。キューが無ければ gh pr merge --auto を試し、拒否されたら
# --match-head-commit で HEAD を固定した通常のマージに落とす。どの経路でも、最後に PR がキューにあれば
# PARTIAL_SUCCESS を返す。先に必須のチェック、レビューの完了、未解決のレビュースレッドを確かめる（自動マージが無効な場では
# --auto がすぐマージすることがあるため）。
set -euo pipefail

if [[ -z "${HOME:-}" ]]; then
  # TAKT は固定コマンドに HOME を渡さない。gh と cargo は HOME の下の認証情報と道具を使う。
  HOME=$(eval printf '%s' "~$(id -un)")
  export HOME
fi

# xtask はワークスペースの中でビルドし（rust-toolchain.toml と .cargo/config.toml がワークスペースの版で効く）、
# gh と git が呼び出し元のリポジトリを見るように、作業ディレクトリを変えずに動かす。
repo_root=$(cd "$(dirname "$0")/../.." && pwd)
(cd "$repo_root" && CARGO_TARGET_DIR="$repo_root/target" cargo build --quiet --locked --package xtask)
exec "$repo_root/target/debug/xtask" merge-pr "$@"
