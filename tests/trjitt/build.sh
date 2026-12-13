#!/usr/bin/env bash
# Run on an isolated build machine with a fresh public upstream checkout.
set -euo pipefail
tsrc="${1:?path to a disposable trjitt checkout}"
pin=017bb9230425d3ebbaa471b9e254cd38b992f8e4
test "$(git -C "$tsrc" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$tsrc" status --porcelain)"
test "$(git -C "$tsrc" hash-object Trjitt/Cli.lean)" = 0e34e9f6486c1eb1f8f67f2e112dbb267f78568f
# Surface the post-execution input image. The CLI already compares the
# reference, optimized interpreter and both native backends internally.
python3 -I -B - "$tsrc/Trjitt/Cli.lean" <<'PY'
from pathlib import Path
import sys
p = Path(sys.argv[1])
src = p.read_text()
marker = "    let iters := if benchIters == 0 then 10000 else benchIters"
if src.count(marker) != 1:
    raise SystemExit("upstream run-elf output hook changed")
hook = '    IO.FS.writeBinFile "trjitt-output.bin" refVm.mem.input.data\n'
p.write_text(src.replace(marker, hook + marker))
PY
cd "$tsrc"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake build trjitt
