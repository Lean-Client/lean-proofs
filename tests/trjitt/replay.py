"""Run on the isolated build host with the instrumented, pinned CLI."""
from pathlib import Path
from tempfile import TemporaryDirectory
import re
import subprocess
import sys

from vectors import ROOT, sha256, write


def verify(stdout, code, actual, expected):
    # A nonzero Solana custom error still requires a normal VM exit.
    result = re.findall(r"ref-eval\s*:\s*exitCode=.*?\((\d+)\), r0=(\d+) .*?cuUsed=(\d+)", stdout)
    if len(result) != 1 or result[0][:2] != ("0", code):
        raise ValueError(f"expected a normal halt with r0={code}, got {result}")
    if "bit-exact vs ref PASS" not in stdout:
        raise ValueError("missing native JIT comparison")
    if actual != expected:
        first = next((i for i, (x, y) in enumerate(zip(actual, expected)) if x != y),
                     min(len(actual), len(expected)))
        raise ValueError(f"post-execution input differs at byte {first}")
    return result[0][2]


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
        for row in rows:
            name, file, code, before, after = row.split()
            source = work / (name + ".in")
            expected = (work / (name + ".out")).read_bytes()
            if sha256(source.read_bytes()).hexdigest() != before or sha256(expected).hexdigest() != after:
                raise ValueError("changed fixture")
            post = work / "trjitt-output.bin"
            post.unlink(missing_ok=True)
            try:
                proc = subprocess.run([exe, "run-elf", ROOT / file, "--input-file", source,
                                       "--iters", "1", "--cu", "200000"],
                                      cwd=work, capture_output=True, text=True, timeout=60)
                if proc.returncode:
                    raise ValueError(f"CLI status {proc.returncode}: {proc.stderr[-500:]}")
                cu = verify(proc.stdout, code, post.read_bytes(), expected)
                print(f"PASS {name}  r0={code}  trjitt CU={cu}", flush=True)
            except (ValueError, FileNotFoundError, subprocess.TimeoutExpired) as exc:
                failures.append(name)
                print(f"FAIL {name}  {exc}", flush=True)
        print(f"{len(rows)-len(failures)}/{len(rows)} matched")
    if failures:
        raise SystemExit("mismatches: " + ", ".join(failures))


if __name__ == "__main__":
    replay(Path(sys.argv[1]).resolve(strict=True))
