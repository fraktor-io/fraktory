#!/usr/bin/env bash
# scripts/mutate-model-changes.sh [--group <attractor|tooling>] <event> [<base> [<output>]]
# 実行対象があれば true、なければ false を返す。定義ごとの理由は標準エラーに、
# 選んだ定義のパスは指定されたファイルに NUL 区切りで書く。定義が不正なら失敗する。
# PR 以外、比較できる base がない場合、git diff 失敗時は全件実行する。
set -euo pipefail

# xtask はワークスペースの中でビルドし（rust-toolchain.toml と .cargo/config.toml がワークスペースの版で効く）、
# git が呼び出し元のリポジトリを見るように、作業ディレクトリを変えずに動かす。
repo_root=$(cd "$(dirname "$0")/.." && pwd)
(cd "$repo_root" && CARGO_TARGET_DIR="$repo_root/target" cargo build --quiet --locked --package xtask)
exec "$repo_root/target/debug/xtask" mutate-model-changes "$@"
