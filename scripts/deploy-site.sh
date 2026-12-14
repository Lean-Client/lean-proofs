#!/usr/bin/env bash
# Deploy the site (web/) to production from a clean export of HEAD: no key files, no working-tree changes.
# Hosted functions and browsers have different RPC access rules. Create
# both configs only in the disposable export. Never echo deployment output.
set -euo pipefail
# The two independent sites have web as their Vercel root. Ship only the
# committed web tree that was pushed to the matching organization repository.
# Neither target uses the Proofs/Launch runtime configuration injection.
if (( $# )); then
  [[ $# == 2 && $2 =~ ^[0-9a-f]{40}$ ]] || { echo 'Expected --client or --amm and a full commit SHA.' >&2; exit 2; }
  case "$1" in
    --client)
      project=leansol
      source_repo=/home/ubuntu/leanClient
      upstream=lean-Solana-client
      project_link="$source_repo/web/.vercel/project.json"
      ;;
    --amm)
      project=lean-amm
      source_repo=/home/ubuntu/lean-amm
      upstream=lean-amm
      project_link="$source_repo/.vercel/project.json"
      ;;
    *) echo 'Unknown site.' >&2; exit 2 ;;
  esac
  [[ "$(git -C "$source_repo" remote get-url origin)" == "git@github.com:Lean-Client/$upstream.git" ]]
  [[ "$(git -C "$source_repo" rev-parse --verify "$2^{commit}")" == "$2" ]]
  [[ "$(git -C "$source_repo" ls-remote origin refs/heads/main | cut -f1)" == "$2" ]]
  out=$(mktemp -d)
  trap 'rm -rf -- "$out"' EXIT
  git -C "$source_repo" archive "$2" web | tar -xf - -C "$out"
  python3 -I -B - "$project_link" "$project" "$out" <<'PY_SITE'
import json, pathlib, re, sys
link, name, target = sys.argv[1:]
meta = json.loads(pathlib.Path(link).read_text())
if meta['projectName'] != name:
    raise SystemExit('Unexpected Vercel project')
site = pathlib.Path(target)
for p in (site / 'web').rglob('*'):
    if p.is_symlink() or p.name.startswith('.env') or p.name in {'.vercel','.ssh','keys','node_modules'} or 'keypair' in p.name.lower():
        raise SystemExit('Unexpected file in the web export')
    if p.is_file() and re.search(rb'(?i)BEGIN [A-Z ]*PRIVATE KEY|https?://[^\s]*helius[^\s]*api.key=[A-Za-z0-9_-]{12,}', p.read_bytes()):
        raise SystemExit('Unexpected credential in the web export')
(site/'.vercel').mkdir()
(site/'.vercel/project.json').write_text(json.dumps({k:meta[k] for k in ['projectId','orgId','projectName']}))
PY_SITE
  vercel --cwd "$out" --prod --yes
  exit
fi
repo=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
eval "$(grep -E '^HELIUS_RPC_URL=' /home/ubuntu/dbc-launcher/.env.local | sed 's/^/export /')"
[ -n "${HELIUS_RPC_URL:-}" ] || { echo "no HELIUS_RPC_URL"; exit 1; }
browser_file="$HOME/.config/lean-client/site-browser-rpc"
[[ -f "$browser_file" && ! -L "$browser_file" && "$(stat -c '%a' "$browser_file")" == 600 ]] || { echo "Missing private browser RPC setting"; exit 1; }
export LEAN_BROWSER_RPC_URL
IFS= read -r LEAN_BROWSER_RPC_URL < "$browser_file"
umask 077
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
git -C "$repo" archive HEAD | tar -x -C "$out"
python3 -I -B - "$out/web" <<'PY_RPC'
import os, pathlib, re, sys, urllib.parse
web = pathlib.Path(sys.argv[1])
server = os.environ["HELIUS_RPC_URL"]
browser = os.environ["LEAN_BROWSER_RPC_URL"]
template = (web / "config.js").read_text()
def valid(url):
    return re.fullmatch(r"https://[a-zA-Z0-9.-]+/[a-zA-Z0-9._~%/?=&+-]*", url)
if "__MAINNET_RPC__" not in template or not valid(server) or not valid(browser) or server == browser:
    raise SystemExit("Two different HTTPS RPC settings and a clean template are required")
def render(url):
    return template.replace("__MAINNET_RPC__", url)
public = render(browser)
if server in public or any(v in public for v in urllib.parse.parse_qs(urllib.parse.urlparse(server).query).get("api-key", [])):
    raise SystemExit("Server credential found in browser config")
(web / "browser-config.js").write_text(public)
(web / "config.js").write_text(render(server))
PY_RPC
unset HELIUS_RPC_URL LEAN_BROWSER_RPC_URL
mkdir -p "$out/web/.vercel" && cp /home/ubuntu/lean-proof-market/web/.vercel/project.json "$out/web/.vercel/"
cd "$out"
if ! vercel deploy --cwd web --prod --yes >/dev/null 2>&1; then
  echo "Production deployment failed. Check Vercel project and login status."
  exit 1
fi
echo "Production deployment ready"
