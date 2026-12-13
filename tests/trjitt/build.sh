#!/usr/bin/env bash
# Run on an isolated build machine with a fresh public upstream checkout.
set -euo pipefail
tsrc="${1:?path to a disposable trjitt checkout}"
pin=017bb9230425d3ebbaa471b9e254cd38b992f8e4
test "$(git -C "$tsrc" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$tsrc" status --porcelain)"
test "$(git -C "$tsrc" hash-object Trjitt/Cli.lean)" = 0e34e9f6486c1eb1f8f67f2e112dbb267f78568f
# Review the same small CLI-only diff by running cli_patch.py separately.
python3 -I -B "$(dirname "$0")/cli_patch.py" "$tsrc" | git -C "$tsrc" apply -
git -C "$tsrc" diff --check
test "$(git -C "$tsrc" diff --name-only)" = Trjitt/Cli.lean
cd "$tsrc"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build trjitt
