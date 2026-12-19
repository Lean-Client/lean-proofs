#!/usr/bin/env bash
# Run from any directory. Use the tracked ELF without rebuilding the farm.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
sha256sum -c scripts/elf-p4.sha256
mkdir -p FarmAudit/Built
node scripts/built-gen.mjs build/lean_farms.so lean_farms FarmAudit/Built
lake build +FarmAudit.FarmElfP4:olean
# Reuse the existing ELF reader check with the current program import.
tmp=$(mktemp -d)
trap 'rm -f "$tmp/CheckBuilt.lean"; rmdir "$tmp"' EXIT
sed 's/^import Proof\.Built\./import FarmAudit.Built./' scripts/CheckBuilt.lean > "$tmp/CheckBuilt.lean"
lake env lean --run "$tmp/CheckBuilt.lean" build/lean_farms.so
lake env lean -DwarningAsError=true scripts/CheckElfP4.lean
