"""Emit a git-apply patch for the pinned trjitt CLI. No VM or JIT edits."""
from difflib import unified_diff
from pathlib import Path
import sys


def patch(src):
    def edit(marker, change):
        nonlocal src
        lines = src.splitlines(keepends=True)
        matches = [i for i, line in enumerate(lines) if marker in line]
        if len(matches) != 1:
            raise ValueError(f"expected a unique line containing {marker!r}")
        i = matches[0]
        lines[i] = change(lines[i].rstrip("\n")) + "\n"
        src = "".join(lines)

    # Preserve ordinary calls, including the built-in smoke test.
    edit("heapSize : Nat := 32768", lambda s: s.replace(
        " : IO Unit", "\n    (expectPostInput? : Option String := none) : IO Unit"))
    edit("let cuUsed := (cuLimit - refVm", lambda s: '''  if let some path := expectPostInput? then
    let expected ← IO.FS.readBinFile path
    let actual := refVm.mem.input.data
    if actual != expected then
      let mut i := 0
      while i < min actual.size expected.size && actual[i]! == expected[i]! do
        i := i + 1
      throw <| IO.userError s!"{sourceLabel}: post-input mismatch at byte {i} (actual {actual.size} bytes, expected {expected.size})"
    IO.println s!"[run-elf] post-input matched ({actual.size} bytes)"
''' + s)
    edit("inputFile?     :", lambda s: s + "\n  expectPostInput? : Option String := none")
    edit('"--input-file" ::', lambda s: '''    | "--expect-post-input" :: path :: tl =>
      if path.startsWith "--" then throw "missing --expect-post-input path"
      if o.expectPostInput?.isSome then throw "duplicate --expect-post-input"
      go tl { o with expectPostInput? := some path }
    | ["--expect-post-input"] => throw "missing --expect-post-input path"
''' + s)
    edit("| none => runElfSelfTest", lambda s: '''      | none =>
        if opts.expectPostInput?.isSome then
          throw <| IO.userError "--expect-post-input requires an ELF file"
        runElfSelfTest backend?''')
    edit("runElfBytes path bytes", lambda s: s + "\n          (expectPostInput? := opts.expectPostInput?)")
    edit('IO.println "    --input-file', lambda s: s +
         '\n    IO.println "    --expect-post-input <path> Compare the final input region with a binary file"')
    return src


if __name__ == "__main__":
    filename = "Trjitt/Cli.lean"
    original = (Path(sys.argv[1]) / filename).read_text()
    sys.stdout.writelines(unified_diff(original.splitlines(True), patch(original).splitlines(True),
                                       "a/" + filename, "b/" + filename))
