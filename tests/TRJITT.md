# Replay a proof payout and an AMM v2 liquidity lock

A 1 SOL proof bounty should pay the winner 950,000,000 lamports, send 50,000,000 to the fee account and return the vault's rent reserve to the sponsor. A wrong winner should receive nothing. Both cases can return normally from the VM. To tell them apart, check the program return code **and the balances and data it left behind**.

This experiment runs the deployed Proof Market and Lean AMM v2 binaries with synthetic accounts. The [original replay](https://github.com/Lean-Client/lean-proofs/actions/runs/49140288940) matched all 19 cases against expectations also checked in LiteSVM. The [CLI patch run](https://github.com/Lean-Client/lean-proofs/actions/runs/49140932687) matched all 19 with the optional flag, passed the ordinary CLI check and rejected both deliberately broken outputs.

## What we can contribute to trjitt

[trjitt's mainnet corpus](https://github.com/emberian/trjitt/blob/017bb9230425d3ebbaa471b9e254cd38b992f8e4/corpus/mainnet.sha256) already includes the exact Proof Market binary. The [fixture generator](trjitt/vectors.py) gives it funded vaults, award instructions with synthetic signer flags and valid payout recipients so it reaches real account writes. The AMM cases exercise the permanent lock instruction used during Fair Launch settlement.

The proposed `run-elf --expect-post-input <path>` compares the guest input region after execution with a binary file. It reports the first differing byte and both lengths on mismatch. It leaves the guest, interpreter, optimizer and JITs alone. [Generate the CLI diff](trjitt/cli_patch.py) against the pinned checkout below. The patch is available here for review and has not been merged upstream.

| Instruction | Successful cases | Rejections |
| --- | --- | --- |
| Proof Market award | Record the winner and commitment | Stale expiry, wrong checker, index outside the round |
| SOL payout | Close at 19, 20, 21, 1,000,000,000 or 1,052,631,578 lamports, or retain a receipt at 1,000,000,019 | Wrong winner, wrong fee recipient, missing award, early release |
| AMM v2 permanent lock | Lock one unit or the entire 2,000,000-unit position | Excess amount, different NFT holder, different pool |

The `award` output and the `pay-1000000000-close` input share the same vault and winner balances, owners and account data. Each instruction runs separately.

The 19, 20 and 21 lamport cases check the first fee rounding boundary. At 1,052,631,578 lamports the recipient should get exactly 1 SOL. For a full lock the position should have zero unlocked units and 2,000,000 permanently locked units, and the pool's locked total must increase by the same amount.

## From a Lean statement to a concrete binary test

| Lean statement | Corresponding fixture |
| --- | --- |
| [`releaseSol_one_sol`](../Market/InstantProofs.lean#L375-L399) specifies the balances after a successful 1 SOL release under its layout assumptions. | `pay-1000000000-close` checks the branch with no outstanding receipt, including the sponsor's 4,120,320 lamports. |
| [`fee_split`](../Market/Proofs.lean#L2147-L2149) gives conservation and the rounding bounds for any natural number. | `pay-19-close`, `pay-20-close` and `pay-21-close` expect fees of 0, 1 and 1 lamports. |
| [`stale_expiry_rejected`](../Market/InstantProofs.lean#L226-L232) excludes a successful instant award if the expected expiry differs. | `stale-expiry` sends 86,399 against 86,400 and checks error 10 and unchanged bytes. |

The source theorems quantify over states satisfying their assumptions. The fixtures check selected instances on the compiled binaries. A useful translation validation target is to connect the source layout and balance equations in `releaseSol_one_sol` to the loader's serialized accounts for every admissible 1 SOL release.

## Reproduce it

Use a fresh Linux x86-64 build machine with Python 3, Git, Rust with Cargo and Lean 4.36.0 with Lake. Start in the root of this repository at [ff62210](https://github.com/Lean-Client/lean-proofs/commit/ff62210d1d427def9ea28ac71049a31eb8b054e5). Both program files are included. Replay needs no wallet or RPC. The [workflow](../.github/workflows/trjitt.yml) pins the Lean archive digest and runs the trjitt checks on a disposable GitHub-hosted machine.

**1. Cross-check the fixtures in LiteSVM.** The Rust test decodes the same buffers and checks each instruction's outcome and account state in a new LiteSVM instance. It uses the locked dependencies, including LiteSVM 0.18.2. This is a separate check from the trjitt workflow.

```sh
cargo test --release --locked --manifest-path tests/Cargo.toml --test trjitt -- --nocapture --test-threads=1
```

**2. Inspect the patch, build and replay.** The build script requires a clean checkout at the exact upstream commit. It applies the previewed diff only to the disposable checkout.

```sh
set -eu
work=$(mktemp -d)
src="$work/trjitt"
mkdir "$src"
git -C "$src" init -q
git -C "$src" fetch --no-tags --depth=1 https://github.com/emberian/trjitt.git 017bb9230425d3ebbaa471b9e254cd38b992f8e4
git -C "$src" checkout -q --detach FETCH_HEAD
python3 -I -B tests/trjitt/cli_patch.py "$src" > "$work/post-input.patch"
cat "$work/post-input.patch"
LEAN_NUM_THREADS=4 bash tests/trjitt/build.sh "$src"
cli="$src/.lake/build/bin/trjitt"
python3 -B tests/trjitt/replay.py "$cli"
```

**3. Inspect one payout.** Keep the same shell. The generator verifies both ELF hashes before writing the inputs and expectations. Each [manifest](trjitt/manifest) row pins the case name, binary, expected return code and both buffer hashes.

```sh
python3 -I -B tests/trjitt/vectors.py "$work/fixtures"
casefile="$work/fixtures/pay-1000000000-close"
"$cli" run-elf build/market-instant.so --input-file "$casefile.in" \
  --expect-post-input "$casefile.out" --cu 200000 --iters 1
```

The [replay driver](trjitt/replay.py) requires a normal VM exit, the expected `r0`, matching bytes and the native comparison result. It also runs the ordinary CLI without the flag, changes one expected byte, and truncates an expected buffer. Both altered files must fail at the correct offset.

## Which mainnet builds were checked?

At finalized slot **481,091,505** we compared both files with the loader's ProgramData accounts, excluding their 45-byte headers. Both programs had upgrade authorities at that slot. A later deployment needs a new comparison.

| Program | Deployment slot | File size | File SHA-256 |
| --- | ---: | ---: | --- |
| [Proof Market](https://explorer.solana.com/address/AE7m5Xh5aSFEBLsxV2Jukm87yswsC7QnNAt8iSvLkJEj) | 480,778,784 | 28,696 | `75df0a68b74f59f6d97d6bc7b9f6d530d66362be63840eb53251f362946405f4` |
| [AMM v2](https://explorer.solana.com/address/E7t84KhzNoYonT5UmzYKPVvW3WJKazj2Q34A1fhiCDJs) | 480,486,410 | 44,616 | `487a7a9b77bdb4a2f12bea1482d107440af0ebce31aad5214338e36756d8e640` |

Proof Market fills its allocation. AMM v2 has 89,232 bytes of loader capacity. Its first 44,616 bytes matched the file and every remaining byte was zero. The full padded payload hashes to `a63b91054d46052e87021c84cf9904d2f368b8385ca6a59a3b91c6d21fa4181d`.

## How far the evidence goes

- [trjitt](https://github.com/emberian/trjitt/blob/017bb9230425d3ebbaa471b9e254cd38b992f8e4/Trjitt/Cli.lean) compares its reference and optimized interpreters and two native JIT paths. The fixture adds an independent expected result. Compute units are compared inside trjitt only.
- [LiteSVM](tests/trjitt.rs) checks balances, data, owners and executable flags after runtime processing. A closed account may disappear. The guest check additionally expects the pre-cleanup vault buffer to be zeroed. The two environments agree on the chosen outcomes, with different observation points.
- All accounts are synthetic. Signature verification is disabled, signer flags are supplied, and the clock is fixed at slot 1 and Unix time 0. A fixture can start from an already funded vault or an existing position. These tests leave funding, signature verification, complete launch settlement and live transactions outside their scope.
- These are finite execution checks. Proving equivalence from Lean source through our compiler to deployed bytecode requires a separate argument. A useful next collaboration would be to replay a swap with SPL Token cross-program calls and check the token balances on both success and rollback.
