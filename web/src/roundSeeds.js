// Rounds Lean Client listed by hand (not registered through register_bounty_round): kept in the code, checked like
// every other round, and shown as "listed by Lean Client". Round 17: Toly's README (github.com/aeyakovenko/percolator-cli,
// the ROUND block of 2026-12-25) and mainnet-r17.json / mainnet-r17.CERTIFIED there.
const REPO = "https://github.com/aeyakovenko/percolator-cli";
export const SEEDS = [{
  version: 1, id: "percolator-r17", name: "Percolator round 17: take it", team: "Toly (Anatoly Yakovenko)",
  summary: "A perpetuals DEX on Solana holds real USDC in the accounts listed. Whoever gets it out through a bug keeps it. Nothing is paid for reports.",
  rules_url: `${REPO}#readme`, cluster: "mainnet-beta",
  programs: [
    ["Core (the DEX)", "5wKJyhyfQg7gWXkk6s8pMCCLBAFwzXJgsDNozaDDsGcp", "02ac408ab31285572d2da7a64c628ac7b5432a99470f1c15376c1e3853fc26bf"],
    ["Insurance pools", "Gd4tR9tp52ytHpZBmFUWQtKpRmBeNvzs6hj1tJfAWEMd", "c6ecb9d0f9c31bd3c69146a7e0e39c1c6e47f2a044c013ca5901531385fe18ec"],
    ["Reward auctions", "9rTjz8B1BMDeppTZprA8NPGUEL5oNWex7D7drwd4XZez", "231e8039199b84627341254749da1030d07b1456c539266606598c5321f47b5a"],
    ["Oracle adapter", "9Lcm7g1dEnyxr1d2LMoaKiU98tMZfBLhHwAiYfTERn1D", "99bd4b17936941b51f25f30bbf4420c2120f8bb5f1cf3ce20e9fded940f1ff64"],
    ["PropAMM (market maker)", "4WTUSzX5NFGt2v7vwQhrhBCjHSN8C9vWdXFrNQR5NFmR", "18e67cde02b55ef02ceba9f6ab7dbaf67dcd6f055a2bb4af208f08885d1227bd"],
  ].map(([name, address, certified_sha256]) => ({ name, address, certified_sha256 })),
  prizes: [
    ["A trader with 2 markets", "AR4X6d2ixxLVp9uG8juicPkZ22RS3LxkSpeXfzhxaKuY", "percolator_portfolio"],
    ["A trader with 1 market", "8wbJ6rWi6oNMd4jk33YTLBLzCHRTT3BzqpVYeR8t5aQw", "percolator_portfolio"],
    ["A trader with 1 market", "6v5LYV7jQ5hKASsCjVwUwvrfVuwxTFQRfqSSx2rAVKam", "percolator_portfolio"],
    ["The market maker", "G8oHVXDFBgr4KzJo8xUsCZ8yCK7HKkpGnjPz2Epr4VMD", "percolator_portfolio"],
    ["BTC insurance pool", "J7ZQ9jJCm24LekawJW2Qc4q5js8s59Pf77Qh5bcYjib4", "percolator_pool"],
    ["BTC buffer pool", "2J7cABMLpN1RCB2xk7ZyNU5c7eWN6BLwg8jWGqe2PjXL", "percolator_pool"],
    ["ETH insurance pool", "Bmf9bGAttVm8mQgoRMpzaN46hwGhtbh6dzvUuDk8mxVY", "percolator_pool"],
    ["ETH buffer pool", "4tykzQeecrd7xAEyK1yNke4jNyqM4aaaAnjCeWhonNhN", "percolator_pool"],
  ].map(([label, address, kind]) => ({ label, address, kind })),
  start: "2026-12-25T04:59:00Z", end: null,
  links: [{ label: "percolator-cli", url: REPO }, { label: "Proof ledger", url: `${REPO}/tree/main/proof-ledger` }],
}];
