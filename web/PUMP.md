# Pump.fun Fair Launch on the website

The website only offers this path for a pinned Pump.fun launch release detected on the selected network. The [mainnet program](https://explorer.solana.com/address/5VPphVmfguUSQP5qL3CWnxRZWmZZXxGw8ThZWgComMjX) is frozen. See the [source checks and replay steps](https://github.com/Lean-Client/lean-launch/blob/6336c53035839d27d588bab7361b10e0d1a5a0bf/PUMP.md). Opening a link or restoring a local draft cannot turn it on.

## Creator flow

1. In **Create a Fair Launch**, select **Pump.fun**. Enter a new token name and symbol. Add project details or use a public HTTPS or IPFS metadata file with an image. The website asks separately before publishing files to IPFS.
2. Under **Sale terms**, choose a minimum and maximum in native SOL. The initial minimum is 1 SOL or the maximum if lower. The initial maximum is the gross amount needed to buy the full initial curve inventory at the current quote. You can lower it. The website reads the Pump.fun settings and includes the Lean fee, Pump.fun’s initial fee, its extra fee for buying in the creation slot and the creator fee. **Refresh** rechecks the quote. **Use maximum** sets the hard cap to that figure.
3. Select a fixed wallet limit, a dynamic percentage or no wallet limit. Choose proportional allocation or stop deposits at the cap. Either way, settlement waits until closing. Open immediately or set a future opening. The contribution window can last 24 hours to 30 days.
4. Check **Curve buy** and **Review**. The funding terms become fixed at announcement. There is no cancellation. The creator’s wallet is the Pump.fun creator. The token and the contributor vault do not yet exist. The website checks the release and the quote again before publishing files or asking for a transaction.

## Contributors and settlement

After closing, anyone can settle a successful sale before its deadline. The settlement transaction creates the mint and buys on the fresh bonding curve. Lean takes 5% of accepted SOL, rounded down in lamports. The balance covers the purchase and Pump.fun fees. The wallet settling the sale pays account rent and network fees.

The quoted token count changes with the total raised. Each receipt gets a proportional share of the actual purchase and any excess SOL. Both amounts round down separately for each receipt. There is no team share, handover or separate liquidity position. Pump.fun governs the curve and any later migration.

If the minimum is missed, contributors can request their SOL after closing. If the sale does not settle within 48 hours of closing, contributors can request a full refund. A change to Pump.fun’s code or terms can block settlement. Return to the sale or **My Fair Launches** to review each claim or refund.

## Offline checks

Run these from the website directory with the existing dependencies and a local Chromium installation. The browser tests accept `PLAYWRIGHT_CORE` as the path to the installed Playwright Core module.

```sh
node --test --test-concurrency=1 test/pumpUI.mjs test/presaleTools.mjs
node test/pumpBrowser.mjs
node test/presaleToolsBrowser.mjs
```

The Pump.fun browser test registers a synthetic devnet pin in its in-memory bundle. Its local ledger supplies sale, clock, rent, fee, receipt, mint and vault account bytes. The browser intercepts every request and declines every transaction prompt. No release settings are written.
