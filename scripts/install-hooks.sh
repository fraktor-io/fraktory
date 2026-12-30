#!/usr/bin/env bash
# .githooks のフックを、今いるリポジトリの共有の hooks ディレクトリに写す。
# 共有の hooks ディレクトリはすべての git worktree から使われるので、フックの無い古いブランチの worktree でも効く。
# core.hooksPath に相対パスを入れる方法は、worktree ごとのチェックアウトから探すので、フックの無いブランチでは効かない。
set -euo pipefail

source_dir=$(cd "$(dirname "$0")/.." && pwd)/.githooks

if hooks_path=$(git config core.hooksPath); then
  printf 'core.hooksPath=%s が設定されているので、共有の hooks ディレクトリのフックは使われません。設定を外してから実行してください。\n' "$hooks_path" >&2
  exit 1
fi

hooks_dir="$(git rev-parse --path-format=absolute --git-common-dir)/hooks"

# refuse_foreign <フックの名前> <このリポジトリのフックだけが持つ文字列>
refuse_foreign() {
  if [[ -e "$hooks_dir/$1" ]] && ! grep -q "$2" "$hooks_dir/$1"; then
    printf '%s には別のフックがあります。上書きしないので、中身を確かめてから移してください。\n' "$hooks_dir/$1" >&2
    exit 1
  fi
}

refuse_foreign pre-push FRAKTORY_ALLOW_PUSH_TO_MAIN
refuse_foreign commit-msg FRAKTORY_TOOLS_WORKSPACE

mkdir -p "$hooks_dir"
for hook in pre-push commit-msg; do
  cp "$source_dir/$hook" "$hooks_dir/$hook"
  chmod +x "$hooks_dir/$hook"
  printf '%s を入れました。\n' "$hooks_dir/$hook"
done
