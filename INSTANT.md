# First instant SOL vault

This is a candidate for a new market deployment. No program, config, funding signature or external workers have been enrolled. The live site and MCP offer a devnet practice archive. The old backend has its own access policy. Removing the upload controls cannot stop previously deployed services.

## The reward

The [AMM v2 reserve challenge](market-challenges/RequireSolvent/README.md) asks when both token vaults cover the reserves and unpaid LP and protocol fees, including additions that would overflow. A solution must prove `Solution.target : Bounty.Target` for the packaged Lean source. This task covers the helper function. It does not establish the behavior of the compiled AMM, whole transactions or actual pool balances. Two other statements in [the kit](market-challenges/README.md) are proposals only.

| Item | Candidate |
| --- | --- |
| AMM v2 subject | `E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs` |
| Statement manifest SHA-256 | `3b30e16d30e8e47036c5ce97c11a7d020ccb9f45f27d843a92abc11c108f461f` |
| [Package](market-challenges/RequireSolvent.tar.gz) SHA-256 | `4ed26ce295fdf02d8fd1a7db87f3144ffb3049ce2dee0f9d5c02ff28e2130e03` |
| Market ELF | `build/market-instant.so`, 28,696 bytes |
| Market SHA-256 | `75df0a68b74f59f6d97d6bc7b9f6d530d66362be63840eb53251f362946405f4` |
| Initial sponsor stake | 1,000,000,000 lamports |
| Initial payout | 950,000,000 lamports to the winner and 50,000,000 to the fee account |
| Separate sponsor base | 4,120,320 lamports, returned when the vault closes |

A contribution increases the reward. Before the end of the term the sponsor may cancel only when there are no submissions or outstanding receipts. The fee is 5% of the actual SOL reward, rounded down. The base is excluded. Program and config accounts, network fees and the checker's fee balance are separate. The configured governance delay still applies to key changes.

## How an award works

1. A wallet commits to a digest of the exact compressed solution bytes, bound to the vault and payee. The app and MCP use the prover's wallet as payee. The transaction includes the next index and the expiry observed on chain. If another submission wins the index, refresh and review again.
2. After finalization, the solver uploads the same archive and keeps the signed receipt. The proposed reveal window is 7,200 seconds from the Submit block time. A commitment made before the deadline can still be revealed within its window during the configured grace period. The wallet signature and the upload are separate actions. Proofs, logs and verdicts may become public.
3. An external API validates the format, records the receipt and leases the build. Only a dedicated external build host elaborates solution source. A different host builds the approved statement, checks the export with Lean's kernel and Nanoda, compares the declarations reachable from the pinned target, and checks the permitted axioms. Con-ron is advisory. See [worker enrollment](checker/OFFHOST.md).
4. The signer gives priority to the lowest accepted on-chain index. Earlier unresolved indices must be rejected, refused or lapsed first. Missing chain data, a mismatched image, an inactive key or an uncertain transaction can delay payment. The 86,400 second refusal threshold is for defined unresolved cases. It is not a waiting period on a valid award.
5. The signer publishes the verdict, verifies the funded round and earlier results, simulates the pair and submits `Award` and `Release` in one [Solana transaction](https://solana.com/docs/core/transactions). Both succeed together or neither takes effect. There is no veto interval for this vault. A persisted signature is reconciled at finality before retrying. Without an award before expiry plus grace the market's refund path applies.

**Trust boundary.** Solana checks the authorized signer's transaction. Lean verification happens off chain. The signer can direct a payment and an instant release has no review window. The builder supplies the link between submitted source and the exported proof. The signer independently verifies the receipt, commitment, statement and export, but does not rebuild submitted source. A dishonest builder could misattribute a valid export or withhold work. The backend supplies availability, queueing and receipt times. Protect all three roles independently. The release also depends on the program upgrade authority while it exists.

## Compatibility

This change has its own entry point, `Market.entrypointInstant`. Only newly posted canonical SOL vaults on this build snapshot zero payout delay. The existing delayed mainnet and devnet binaries retain their original layouts and bytes. A config's governance delay has a 172,800 second minimum on the new build.

| Instruction on a zero-delay SOL vault | Encoding |
| --- | --- |
| Submit, 45 bytes | tag 3, commitment (32 bytes), expected index (u32), expected expiry (u64) |
| Award, 77 bytes | tag 4, index (u32), commitment (32 bytes), verdict digest (32 bytes), expected expiry (u64) |

Integers are little-endian. The index and expiry are checked by the program. The indexer reads successful finalized top-level and inner instructions from [transaction data](https://solana.com/docs/rpc/http/gettransaction), so a missing log does not silently skip a submission. This release also pins one funding signature. Reposting at the same address requires a new release and separate history.

## Release checklist

1. Review the build, tests, deployment authority, admin, fee destination, checker, sponsor, term, minimum and grace. Use a new program and config. Keep the release disabled. Do not convert an existing devnet volume, service or key into a public worker.
2. Publish and verify an immutable checker image. Pin its registry digest consistently in `checker/envs.json`, the API, both worker approvals and the web release. The historical local image ID in the current catalog cannot enroll this vault. The digest is part of the canonical address.
3. Provision separate hosts and the dedicated external API with a persistent volume. Follow [OFFHOST.md](checker/OFFHOST.md). Validate each role with its fixed fixture. Keep the funding signature unset. Use the `devnet-archive` profile on the old devnet API only after approval. Ensure the earlier service workers have stopped before accepting any public submissions.
4. Obtain authorization for the program and config transactions. Verify the compiled file, the finalized program and ProgramData link, authority and zero padding. Use [the unsigned planner](scripts/vault-plan.mjs) to derive the new config and canonical vault. Confirm the exact terms on chain. Run both external connected checks. Submit only the reviewed statement for preflight. Inspect the signed statement, its manifest, environment, printed target and expected `MODEL_LEVEL` and `NO_SANITY` flags.
5. Run a controlled integration rehearsal on separate infrastructure. Check receipt recovery, real nested invocations, worker interruption, a stale index, duplicate sends and a valid payout. Use disposable rehearsal identities and test funds. Keep the mainnet pins separate. Stop if the external setup or rehearsed result differs from the reviewed one.
6. Obtain authorization for funding. Recheck the latest rent, release and config, run `checkFunding`, simulate the exact instructions, then post and fund together. Record the finalized signature. Keep the time between posting and enrollment short because the chain clock is running. The contract itself can accept direct commitments before the UI is published.
7. Set the approved funding signature on the API and both workers. Verify one enrolled posting, matching receipts, the correct balance and the checker fee balance. Enable automatic sends only with explicit authorization. Wait for successful worker checks, then enable `LPM_OPEN_SUBMISSIONS=1` on the new API. It requires recent authenticated polls from both roles.
8. Replace `ACTIVE_VAULT = null` in [vaultRelease.js](web/src/vaultRelease.js) with the reviewed public `api`, `cluster`, `market`, `config`, `checker`, `receipt`, `envHash` and `post`. Require two independent mainnet readers. Test the exact release, review the public agent guide, then ship via the approved site release process. Check that the terms, preflight and reward agree on the web page and through MCP.

In an outage, set `LPM_OPEN_SUBMISSIONS=0` on the external API to pause new commitments offered through the app and MCP. Preserve the reveal path, signed receipts, queue, data volume and signer journal. A website pause cannot undo a signed transaction or remove an on-chain submission. Never create a new empty signer volume to retry a payment. Investigate the original signature and finalized state first.

## Offline replay

Use the pinned toolchain and existing dependencies. These checks use source proofs, program fixtures, mock RPC replies and local synthetic transactions. They never lease or execute a visitor's upload.

```sh
export LEAN_NUM_THREADS=4 CARGO_BUILD_JOBS=2
make check-instant NICE='nice -n 19'
nice -n 19 node server/test/run.mjs
cd web
nice -n 19 npm run build
nice -n 19 node test/bountyMcp.mjs
nice -n 19 node test/vaultPanel.mjs
```

[Lean source results](Market/InstantProofs.lean) cover selected guard, timing and release properties. The tests run the compiled market in LiteSVM. A [test program](tests/SubmitCpi.lean) invokes it with a program-derived signer between two direct wallet submissions. The [indexing check](tests/instant-cpi.mjs) reads the resulting instruction trace with the logs removed. The API and signer must recover the same three indices, payees, commitments and expiry. A stale nested submission must roll back the transaction. A complete bytecode refinement and a real off-host rehearsal are still outstanding.
