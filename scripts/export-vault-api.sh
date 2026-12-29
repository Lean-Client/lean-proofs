#!/usr/bin/env bash
# Produce a tested, upload-only tree for the production vault API. The web
# release has a separate backend and is not an API release candidate.
set -euo pipefail
umask 077
root=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
rev=$(git -C "$root" rev-parse --verify HEAD)
if [[ $# != 1 || -e "$1" || -L "$1" ]]; then
  echo "Usage: export-vault-api.sh NEW_OUTPUT_DIRECTORY" >&2
  exit 2
fi
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
mkdir "$scratch/api" "$scratch/tests" "$scratch/tmp"

# Export only committed runtime inputs. Keep tests, application settings,
# local dependencies and data out of both the upload and the Docker image.
git -C "$root" archive "$rev" Dockerfile .dockerignore .railwayignore \
  server/package.json ':(glob)server/*.mjs' \
  checker/{common.mjs,envs.json,standards.json} \
  web/src/{firstVault,invariantMessage,market,pkg,round,roundSeeds}.js |
  tar -xf - -C "$scratch/api"
for name in directory-vault free-proofs proposals rounds; do
  test -f "$scratch/api/server/$name.mjs" || {
    echo "Missing a required vault module. Check the mainnet-vault revision." >&2
    exit 1
  }
done
for name in common.mjs envs.json standards.json; do
  for ignore in .dockerignore .railwayignore; do
    grep -Fxq "!/checker/$name" "$scratch/api/$ignore" || {
      echo "The release excludes checker/$name in $ignore" >&2
      exit 1
    }
  done
done

# The fixture harness starts server/index.mjs from the export through this
# link. Node resolves imports in the actual release, with no installed packages.
git -C "$root" archive "$rev" server/test checker/directory.mjs | tar -xf - -C "$scratch/tests"
ln -s "$scratch/api/web" "$scratch/tests/web"
ln -s "$scratch/api/checker/common.mjs" "$scratch/tests/checker/common.mjs"
for file in "$scratch/api/server/"*.mjs; do ln -s "$file" "$scratch/tests/server/"; done
env -i PATH="$PATH" HOME="$scratch/tmp" TMPDIR="$scratch/tmp" SCRATCH="$scratch/tmp" \
  PORT_SHIFT="${PORT_SHIFT:-0}" node "$scratch/tests/server/test/directory.mjs"
mkdir -- "$1"
cp -R "$scratch/api/." "$1/"
echo "Validated vault API at $rev"
