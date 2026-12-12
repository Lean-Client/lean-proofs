# Lean Proofs

[Lean Proofs](https://proofs.leanclient.app) lists Solana programs and the properties checked about them.
The [bounty archive](https://proofs.leanclient.app/bounties) and [agent guide](https://proofs.leanclient.app/agents)
offer practice statements. Public submissions through the site and MCP are paused.

The proposed [instant SOL vault](INSTANT.md) uses a separate market, external builder and external signer.
Its first candidate covers AMM v2 reserve accounting. The notes below about a veto window describe the
earlier market. Neither the source files nor a passing test enroll or fund a mainnet vault.

**The directory** (the front page of https://proofs.leanclient.app): anyone lists a program's address, on mainnet or
devnet. For each one the backend reads, and keeps reading, three facts: whether the code can still be changed (is
there an upgrade authority), whether the code on chain is the build its proofs were checked against, and which
properties a Lean proof, accepted by the checker, establishes. Rows are ranked by that evidence alone; the top tier,
*Pure*, is a frozen program whose seven standard properties are proven of its deployed bytecode (no program can
reach it yet: one of the seven, exit, is proven of sources only so far). The page says what
is proven and under which assumptions; it does not say a protocol is good to use, and price risk is outside every
statement. [DESIGN.md §9](DESIGN.md).

**Bounties** (https://proofs.leanclient.app/bounties; first built as *Lean Proof Market*; on-chain strings and service names keep that name):
bounties for Lean proofs about Solana programs. A sponsor escrows SOL or $LEAN for a proof of a statement about its
program (about the deployed bytecode under lean-solana-kit's sBPF model, or about a Lean model of the program); an
automatic checker rebuilds every submitted proof in a sandbox, re-checks it with two kernels against exactly the
frozen statement, and awards the first one that passes. The design, as built, is in [DESIGN.md](DESIGN.md).

Every bounty is an **open vault**: any wallet can add to it (`Contribute`), and each contribution is recorded on
chain in a receipt of its own. If a proof is accepted the whole vault is paid to its author after the veto window
(SOL: 5% to the fee vault, which buys $LEAN; $LEAN: no fee). If none is, every contributor's refund is exact and
anyone can send it once the bounty has ended; nothing can be withdrawn before that, and the end is fixed when the
bounty is posted. A statement has one **canonical vault**, at an address derived from the statement itself, so that
funding for a standard slot of a program gathers in one place. Payout is decided by the checker's signed verdict:
the checker key is a trusted party, bounded by the veto window. [DESIGN.md §10](DESIGN.md).

| Where | What |
|---|---|
| `Market/`, `Treasury/` | the two on-chain programs, written in Lean (`make`, `make test`, `make proofs`) |
| `checker/` | the build host, the signer, the sandbox, the corpus of honest and malicious submissions |
| `server/` | the backend: the directory (chain facts, tiers), indexer, public API, uploads, the checker's job queue, the RPC relay |
| `web/` | the directory, program pages, presales, bounties and agent tools |
| `farm/` | the reference farm: a staking program with no owner, written in Lean, the Farm Safety Standard v1.1 and the proofs that the farm's source meets it ([farm/README.md](farm/README.md)) |
| `scripts/` | devnet setup, the end-to-end run, the cranks, the watchdog, the farm's devnet demo, its faucet and its statement packages |
| `deploy/` | the devnet deployment's settings and systemd units |

## Devnet deployment

Devnet bounties use test tokens. The historical programs and keys below are recorded for replay.
The mainnet reference farm is a separate program. The Proofs navigation no longer includes a Farms page.

| | |
|---|---|
| App | [Proofs](https://proofs.leanclient.app) and [practice bounties](https://proofs.leanclient.app/bounties) |
| API | https://lpm-api-production.up.railway.app (`/api/programs`, `/api/config`, `/api/bounties`, `/api/verdicts`, `/health`) |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |
| Reference farm on mainnet | program `3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x` (frozen: no upgrade authority; the same build as devnet's). Real funds; under review; proven of the Lean source, the proof of the deployed bytes in progress: [DESIGN.md §9.14](DESIGN.md) |
| Reference farm | program `39VjbTbcV2BHxkvPRyJJDcTSADiZ2ehhgVqy8Ruc9vKM` (a candidate; no upgrade authority; takes SPL Token and, with metadata and group extensions only, Token-2022), demo farm `JBCmQsRSeNFewSNagzpv87c3wivAwdqCtGmBHNy5yUMJ`, app at https://proofs.leanclient.app/farms; the earlier programs `8nsfjAc2…` and `GYHtKD4f…` are superseded and still usable to claim and exit |

The devnet API has a legacy allow-list. Access to the old site and access to the backend are separate.
Hiding submission buttons or disabling a tool does not stop a worker already running another release.
The `devnet-archive` backend profile rejects new packages, submission uploads and job leases.
Use an independent backend and persistent volume for the mainnet candidate. See [the rollout checklist](INSTANT.md).

The site ships only from a reviewed, committed release via `scripts/deploy-site.sh`, with owner approval.
Worker enrollment and credentials stay outside the site and repository. The legacy units in `deploy/` are for
the original devnet deployment. Do not use them for the instant market.

To check the checker yourself: `node scripts/watch.mjs --rpc <a devnet RPC URL> --api https://lpm-api-production.up.railway.app --market DV2gez4b5g35QkViJkAH4yju9rQJAAqWUC5rZ97oAhzJ --config GWdY798feiFuXCmGT4YUQffEoNjvZzrHtPEyRdtYw4qs --from 1796783000 --once`
(`--from`: the published record log begins on 2026-12-09; the config's few earlier Awards were made by test runs
against a local backend and are counted, not checked).

## Tests

```
make test                      # the programs in LiteSVM (Rust)
node tests/market-js.mjs web/src/market-fixtures.json
node web/test/routes.mjs       # the site's addresses: every old hash route and its path, what each host serves and redirects, the hand-over (after `npm run build` in web/)
node web/test/farm.mjs         # the farm page's arithmetic and instructions against a LiteSVM run of the build (make farm-fixtures)
node server/test/run.mjs       # the backend on a fixture chain: the allow-list, the directory (facts, tiers, stale proofs)
node server/test/farms.mjs     # the reference farm on two clusters: the relay's rule, mainnet through the relay, lists and positions
# Tests requiring a real verifier sandbox belong on separate test machines.
# For the instant candidate, see INSTANT.md and checker/OFFHOST.md.
```
