"""Run on the isolated build host with the pinned CLI and post-input check."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys

from vectors import ROOT, sha256, write


def verify(stdout, code, size):
    # A nonzero Solana custom error still requires a normal VM exit.
    result = re.findall(r"ref-eval\s*:\s*exitCode=.*?\((\d+)\), r0=(\d+) .*?cuUsed=(\d+)", stdout)
    if len(result) != 1 or result[0][:2] != ("0", code):
        raise ValueError(f"expected a normal halt with r0={code}, got {result}")
    if "bit-exact vs ref PASS" not in stdout:
        raise ValueError("missing native JIT comparison")
    if f"[run-elf] post-input matched ({size} bytes)" not in stdout.splitlines():
        raise ValueError("missing post-input comparison")
    return result[0][2]


def invoke(command, work):
    return subprocess.run(command, cwd=work, capture_output=True, text=True, timeout=60)


def controls(command, work, original, expected):
    # This case must exercise actual account writes.
    offset = next(i for i, (x, y) in enumerate(zip(original, expected)) if x != y)
    plain = invoke(command, work)
    if plain.returncode or "post-input matched" in plain.stdout or "bit-exact vs ref PASS" not in plain.stdout:
        raise ValueError("unmodified run-elf invocation failed")
    bad = work / "bad.out"
    changed = bytearray(expected)
    changed[offset] = original[offset]
    for data, first in [(changed, offset), (expected[:-1], len(expected) - 1)]:
        bad.write_bytes(data)
        result = invoke([*command, "--expect-post-input", bad], work)
        marker = f"post-input mismatch at byte {first} ("
        if not result.returncode or marker not in result.stdout + result.stderr:
            raise ValueError(f"expected nonzero status and {marker!r}")
    print("Control checks passed (ordinary CLI, changed byte, truncated output)", flush=True)


def replay(exe):
    failures = []
    with TemporaryDirectory() as td:
        work = Path(td)
        write(work)
        manifest = (work / "manifest").read_bytes()
        if manifest != Path(__file__).with_name("manifest").read_bytes():
            raise ValueError("fixture set differs from the LiteSVM reference")
        rows = manifest.decode().splitlines()
        if not rows:
            raise ValueError("empty fixture set")
        tested = False
        for row in rows:
            name, file, code, before, after = row.split()
            source = work / (name + ".in")
            dest = work / (name + ".out")
            original, expected = source.read_bytes(), dest.read_bytes()
            if sha256(original).hexdigest() != before or sha256(expected).hexdigest() != after:
                raise ValueError("changed fixture")
            try:
                command = [exe, "run-elf", ROOT / file, "--input-file", source,
                           "--iters", "1", "--cu", "200000"]
                proc = invoke([*command, "--expect-post-input", dest], work)
                if proc.returncode:
                    raise ValueError(f"CLI status {proc.returncode}: {proc.stderr[-500:]}")
                cu = verify(proc.stdout, code, len(expected))
                if not tested and code == "0" and original != expected:
                    controls(command, work, original, expected)
                    tested = True
                print(f"PASS {name}  r0={code}  trjitt CU={cu}", flush=True)
            except (ValueError, FileNotFoundError, subprocess.TimeoutExpired) as exc:
                failures.append(name)
                print(f"FAIL {name}  {exc}", flush=True)
        print(f"{len(rows)-len(failures)}/{len(rows)} matched")
    if failures:
        raise SystemExit("mismatches: " + ", ".join(failures))
    if not tested:
        raise SystemExit("no state-changing case for CLI controls")


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve(strict=True))
