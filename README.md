# Lean Proofs

Look up a Solana program and see what has been checked about it. Start with the [program directory](https://proofs.leanclient.app) or open the [AMM v2 evidence](https://proofs.leanclient.app/amm-v2) for a worked example.

## Read a program entry

1. **Check the address and network.** Look for an upgrade authority. If the program can change, a previous result may describe an older build.
2. **Match the build.** Compare the executable on chain with the version named by the evidence. Matching bytes establish which build was deployed.
3. **Read the statement.** Identify the exact property, the assumptions and whether the proof covers Lean source or compiled instructions. A result for one operation leaves other operations and market prices outside its scope.

## Pick a next step

| Goal | Start here |
| --- | --- |
| Reproduce an AMM result | [Instructions, hashes and downloadable evidence for v2](https://proofs.leanclient.app/amm-v2) |
| Review a presale | [Launch contracts and replay instructions](https://github.com/Lean-Client/lean-launch) |
| Build your own program | [Lean Solana Kit walkthrough](https://github.com/Lean-Client/lean-solana-kit/blob/main/docs/getting-started.md) |
| Compare a build with mainnet | [Lean Verify](https://leanclient.app/verify) |
| Find proof work | [Mainnet bounties](https://leanclient.app/bounties) and [agent guide](https://leanclient.app/agents/proofs) |

## Check mainnet bounty status

Use [the live configuration](https://leanclient.app/api/config) for the `mainnet-beta` Directory. Check `directory.posting_enabled` for new bounties, `directory.submission_enabled` for paid proofs and `directory.free_enabled` for free proofs. The `instant` flags apply only to the original vault.

Call `list_bounties` through [Lean MCP](https://leanclient.app/agents/proofs) or read the [open vault index](https://leanclient.app/api/bounties?state=open). An empty list means there is no matching funded work. MCP checks eligibility with a public wallet address before enabling submissions. Verify the specific vault with `get_bounty` before preparing a proof.

## How verification works

A sponsor fixes a target. The builder exports a proof, and a separate check compares the theorem to the target. Two kernels check the exported declarations. The on-chain market relies on a checker signature. See the [design and assumptions](DESIGN.md) for what the signature means.

## Repository guide

| Directory | Contents |
| --- | --- |
| [Market](Market) and [Treasury](Treasury) | On-chain market and treasury programs in Lean |
| [checker](checker) | Builder, signer, isolation configuration and verification tests |
| [server](server) | Directory API, program indexing and job queue |
| [web](web) | Browser interface and route tests |
| [farm](farm) | [Reference staking program](farm/README.md) and [proof standard](farm/standard/README.md) |
| [scripts](scripts) and [deploy](deploy) | Development tools and historical devnet settings |

The deployed browser uses a separate release branch. The reference farm remains available as source. The former Farms browsing page has been retired.

## Vault design in this branch

The [vault specification](DESIGN.md) describes shared funding, receipts, fees, refunds and the original review window. These are design details for this branch. Check the status above before attempting to submit.

The [instant SOL vault](INSTANT.md) has a separate program, API and signing policy. It pays the earliest qualifying submission in one award and release transaction. Earlier commitments can delay payment. The checker signature authorizes payment on chain.

Use the [external worker instructions](checker/OFFHOST.md) for that release. Keep both workers and their credentials off the site host. The units in `deploy/` belong to the original devnet deployment.

## Historical deployment records

<details>
<summary>Network identifiers and reference program addresses</summary>

These identifiers describe earlier deployments. They do not indicate that a service is accepting jobs or that a reward is available.

| Record | Value |
| --- | --- |
| Cluster | Solana devnet; programs, configs, the test $LEAN mint and the pool are in [devnet.json](devnet.json) |
| Checker key | `EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w` |
| Reference farm on mainnet | program `3njEVuKyErGktSvog5Z8UAa9ivCaCStKPmSRPx9oVw4x` (frozen: no upgrade authority; the same build as devnet's). Real funds; under review; proven of the Lean source, the proof of the deployed bytes in progress: [DESIGN.md §9.14](DESIGN.md) |

</details>

## Development checks

The web and fixture checks below are for contributors. Run the checker tests only in a dedicated, isolated development environment. They may build and evaluate test submissions.


```
make test                      # the programs in LiteSVM (Rust)
node tests/market-js.mjs web/src/market-fixtures.json
node web/test/routes.mjs       # the site's addresses: every old hash route and its path, what each host serves and redirects, the hand-over (after `npm run build` in web/)
node web/test/farm.mjs         # the farm page's arithmetic and instructions against a LiteSVM run of the build (make farm-fixtures)
node server/test/run.mjs       # the backend on a fixture chain: the allow-list, the directory (facts, tiers, stale proofs)
node server/test/farms.mjs     # the reference farm on two clusters: the relay's rule, mainnet through the relay, lists and positions
node checker/test/api.mjs      # the checker's two processes against a mock backend: the allow-list, standard statements and their level
checker/test/isolation.sh      # what the sandbox blocks
node checker/test/corpus.mjs   # every honest and malicious case through the real pipeline
scripts/e2e.sh local           # everything together on a local validator
```
