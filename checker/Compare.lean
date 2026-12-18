/-
The comparison of DESIGN.md §3.7: `lean --run Compare.lean STATEMENT.ndjson SOLUTION.ndjson`, exit 0 iff
1. every declaration of the statement's export (the closure of `Bounty.Target`) is in the solution's export with an
   identical `ConstantInfo`,
2. `Solution.target` is a theorem with no universe parameters whose type is exactly `.const Bounty.Target []`,
3. every axiom of the solution's export is `propext`, `Classical.choice` or `Quot.sound`,
4. no declaration of the solution's export is unsafe,
5. declarations with names from Init agree with the running toolchain in both exports.
Both exports are read with the toolchain's own reader, which builds a plain map and adds nothing to this process's
environment. The kernels (leanchecker --from-export, nanoda_bin) check the solution's export separately.
With one argument (preflight, §3.4): the statement's export has `Bounty.Target`, a definition of type `Prop` with no
universe parameters, and conditions 3–5 hold of it.
-/
import LeanExport.Parse
import Lean.Environment
import Lean.Util.Path
import Lean.Util.ReplaceExpr
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- Match LeanExport's default wire representation on the trusted side only. In particular
-- the exporter drops metadata and writes false for every let's nonDep optimization flag.
private partial def asExported (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ body => some (asExported body)
    | .letE n t v body true => some (.letE n (asExported t) (asExported v) (asExported body) false)
    | _ => none

private def exportedInfo : ConstantInfo → ConstantInfo
  | .axiomInfo d => .axiomInfo { d with type := asExported d.type }
  | .defnInfo d => .defnInfo { d with type := asExported d.type, value := asExported d.value }
  | .thmInfo d => .thmInfo { d with type := asExported d.type, value := asExported d.value }
  | .opaqueInfo d => .opaqueInfo { d with type := asExported d.type, value := asExported d.value }
  | .quotInfo d => .quotInfo { d with type := asExported d.type }
  | .inductInfo d => .inductInfo { d with type := asExported d.type }
  | .ctorInfo d => .ctorInfo { d with type := asExported d.type }
  | .recInfo d => .recInfo { d with
      type := asExported d.type
      rules := d.rules.map fun r => { r with rhs := asExported r.rhs } }

-- Compare the declarations an axiom refers to as well as the axiom itself. A matching
-- type expression alone says nothing about the meaning of the names inside it.
def axiomsOk (core : Environment) (e : LeanExport.ExportedEnv) : Except String Unit := do
  for n in e.constOrder do
    let some c := e.constMap[n]? | throw s!"missing {n}"
    if c.isUnsafe then throw s!"unsafe declaration: {n}"
    if c matches .axiomInfo _ then
      unless allowed.contains n && (core.find? n).any (·.isAxiom) do
        throw s!"axiom not allowed: {n}"
    if let some ref := core.find? n then
      unless ref == c || exportedInfo ref == c do
        throw s!"declaration differs from Init: {n}"

def statement (core : Environment) (xs : LeanExport.ExportedEnv) : Except String Unit := do
  let some (.defnInfo t) := xs.constMap[`Bounty.Target]? | throw "statement: no definition Bounty.Target"
  unless t.levelParams.isEmpty && t.type == .sort .zero do throw "statement: Bounty.Target is not a Prop"
  axiomsOk core xs

def check (core : Environment) (xs sol : LeanExport.ExportedEnv) : Except String Unit := do
  statement core xs
  -- a declaration that differs is named before one that is missing
  for n in `Bounty.Target :: xs.constOrder.toList do
    if let some c := sol.constMap[n]? then
      unless some c == xs.constMap[n]? do throw s!"declaration differs from the statement's: {n}"
  for n in xs.constOrder do
    unless sol.constMap.contains n do throw s!"declaration of the statement missing: {n}"
  let some (.thmInfo s) := sol.constMap[`Solution.target]? | throw "no theorem Solution.target"
  unless s.levelParams.isEmpty do throw "Solution.target has universe parameters"
  unless s.type == .const `Bounty.Target [] do throw "Solution.target does not have type Bounty.Target"
  axiomsOk core sol

def read (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun h => LeanExport.parseStream (.ofHandle h)

def main (args : List String) : IO UInt32 := do
  -- Only the installed Init. Do not resolve imports via the caller's LEAN_PATH.
  searchPathRef.set (← getBuiltinSearchPath (← getBuildDir))
  let core ← importModules #[{ module := `Init }] {}
  let r ← match args with
    | [x] => pure (statement core (← read x))
    | [x, s] => pure (check core (← read x) (← read s))
    | _ => IO.eprintln "usage: Compare STATEMENT.ndjson [SOLUTION.ndjson]"; return 2
  match r with
  | .ok () => IO.println "compare: accept"; return 0
  | .error e => IO.println s!"compare: reject: {e}"; return 1
