// Public devnet deployment. No fallbacks to the mainnet Directory.
export const DEV = Object.freeze({
  api:"https://lpm-api-production.up.railway.app",
  cluster:"devnet", genesis:"EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG",
  market:"88nS37ZUkjn15uGo7RoxTW3rPj56nJ11nBApmNMAfEPo",
  config:"Bx9fFP1ZTUjhjDeT5W9xvfjV8mGvehAn8mbDGtQRjKy",
  checker:"EASWoU2JNbjh8PBjzU98WkBfaisLCoiXD6JCxAiykk7w",
  receipt:"CZzvzrpqB137fZHNgP7DFbtPFduGEsXLyStn8mPdWTb2",
  mint:"ErxbqYFSZU4iUvUvXMEmfhdvKB7RLeEwkfEZ2jz3UgzP",
  bytes:24840, sha256:"f1e769138b315484145e73ac518b2e603dc01867ff3992584b061e6d9fcd99aa",
  environment:"lean-4.36.0-kit-0.2.0",
  digest:"sha256:2b3627611d0984189b16cce3d4f8d73b5dab4292b07a54ca729686cb32330c85"
});
// Only the isolated devnet publication path uses this identity. It has
// no sponsor, post transaction or instant-award capability.
export const DEV_FREE = Object.freeze({...DEV,envHash:DEV.digest.slice(7)});
export const devMarket = Object.freeze({program:DEV.market,config:DEV.config,mint:DEV.mint});
export function devnetDeployment(c) {
  return !!c && c.cluster===DEV.cluster && c.market_program===DEV.market && c.config===DEV.config &&
    c.checker===DEV.checker && c.lean_mint===DEV.mint && c.receipt_key===DEV.receipt &&
    c.checking==="open" && !c.archived && c.devnet?.version===1 &&
    c.delay===60 && c.reveal_window===300 && c.refuse_after===600 &&
    Array.isArray(c.environments) && c.environments.some(v=>v?.name===DEV.environment && v.digest===DEV.digest && v.env_hash===DEV.digest.slice(7));
}
