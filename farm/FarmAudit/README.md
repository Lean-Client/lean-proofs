# P4 for the reference farm bytecode

Run this from the repository root with Node.js, Bash, GNU sha256sum and the
Lean toolchain selected by `farm/lean-toolchain` (4.36.0). Lake fetches the
pinned packages on the first run.

```sh
bash farm/scripts/check-elf-p4.sh
```

On a shared system the existing resource wrapper can run the same check from
`farm/` with `scripts/run.sh bash scripts/check-elf-p4.sh`. The default Lake
targets and the historical `Proof/Built` tables stay unchanged.

[FarmElfP4.lean](FarmElfP4.lean) proves

```lean
FarmAudit.elf_p4 :
  FarmSafety.P4 (FarmSafety.ofBuild Spec.Built.lean_farms) LeanFarms.adapter
```

## Exact statement

The [v1.4 definition](../standard/FarmSafety/Standard.lean#L275-L280) quantifies
over a program ID and a chain reachable by **this build**. From that chain,
`SameButRewards` permits arbitrary replacement of the designated reward
fields. On the resulting chain, take a machine satisfying `Machine`, the
build's `on` predicate (`Loaded` and `CpiSeesContents`) and `Loads`.
Assume `TransferCheckedLive` and the adapter's full [ExitCall](../standard/FarmSafety/Standard.lean#L231)
conditions, including the owner's signature and the token, mint, account
and capacity checks.

There exists a run ending in exit code zero. For every chain related to
the final machine by `Stores`, the position's stake is zero and the
destination token amount equals its previous amount plus the full previous
stake. The statement concerns principal. It gives no guarantee of unclaimed
rewards, a compute-unit budget or a concrete reachable position.

## Reading the proof

1. [PrincipalExit](PrincipalExit.lean) constructs the successful execution
   and proves its effect. [RewardSafeExit](RewardSafeExit.lean) uses the
   chain invariant to obtain the result after changes to reward fields.
2. [ReachExit](ReachExit.lean) derives P4 by induction over the build's
   reachable chains, reducing the remaining obligation to invariant
   preservation on the other steps. [HandlerReduction](HandlerReduction.lean)
   classifies successful runs by instruction.
3. [StakeWindowContract](StakeWindowContract.lean) uses
   [Open](OpenStepFromSettlement.lean), [Claim](ElfClaimSafety.lean)
   and [Exit](ElfExitStep.lean) preservation, leaving Stake.
   [FarmElfP4](FarmElfP4.lean) proves the Stake transition and discharges
   the final premise. The proof uses no assumption of whole-program
   refinement to the Lean source.

## What the replay checks

The input is the tracked `farm/build/lean_farms.so` (16,000 bytes, 1,958
instruction words, entry 0). SHA-256:

```text
9b844c16d713dc1b64837b416ee44c30c23f87d5027df24155f454fe57425d1c
```

[Input hashes](../scripts/elf-p4.sha256) pin the build, the standard,
adapter, toolchain, dependency manifest, generator and ELF check from
`3f3984b7133b89408281342ea720b565af696387`. The script generates a local
table under `FarmAudit/Built/`. Lean checks each instruction against
`Spec.decode`. The existing `CheckBuilt.lean` runs with the generated
program import and compares the digest, code, read-only bytes and entry
point using `Spec.ofElf`. This file-to-definition comparison is an
executable test. The kernel theorem starts from that Lean definition.

[CheckElfP4](../scripts/CheckElfP4.lean) checks the exact theorem type and
rejects transitive axioms outside `propext`, `Classical.choice` and
`Quot.sound`. The result concerns the pinned model and ELF. Replay does
not query a live deployment, run the marketplace checker or change the
Directory's bytecode status.
