// A symbol is never a payment instruction. Unknown mints use a shortened
// address. Only exact, on-chain mint identities can receive a familiar name.
import * as L from "./launch.js";
import * as M from "./market.js";

export const knownMints = Object.freeze({
  Es9vMFrzaCERmJfrF4H2FYD4KCoNkY11McCe8BenwNYB:"USDT",
  B2HU7PEkoKmhkMhfZa5tFN3YJdwLeLq6Fg85saoo111:"LEAN",
  LSoLDHpfdqaM4DSe76EX5Yj72ZT14UgLQFb7964QCib:"lSOL",
  JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN:"JUP",
  DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263:"BONK",
  J1toso1uCk3RLmjorhTtrVwY9HJ7X8V9yYac6Y7kGCPn:"JitoSOL",
  mSoLzYCxHdYgdzU16g5QSh3i5K3z3KZK7ytfqcJm7So:"mSOL"
});
export function quoteName(mint) {
  const s=String(mint);
  if(!M.isKey(s))return "SPL";
  if(s===L.NETS.mainnet.usdc)return "USDC";
  return Object.hasOwn(knownMints,s)?knownMints[s]:s.slice(0,5)+"…"+s.slice(-4);
}
export const quoteLabel=l=>l.customQuote?quoteName(l.quoteMint):l.quote?"USDC":"SOL";
export function inspectQuote(mint,a) {
  if(!M.isKey(mint))throw Error("Enter the token mint address on Solana.");
  if(mint===String(L.NATIVE_MINT))throw Error("Choose SOL to raise in native SOL and pair with wrapped SOL.");
  if(!a)throw Error("Mint not found on mainnet. Check the address.");
  const quoteTokenProgram=String(a.owner);
  let decimals;
  try { decimals=L.quoteMintDecimals(mint,a); }
  catch {
    throw Error(quoteTokenProgram===String(L.TOKEN_2022) ?
      "Use a plain or metadata-only Token-2022 raise mint. Transfer fees, hooks and other extensions cannot be used for contributions." :
      "This address is not an initialized SPL mint.");
  }
  return {mint,decimals,quoteTokenProgram,name:quoteName(mint),canFreeze:a.data[46]===1,canMint:a.data[0]===1};
}
export async function readQuote(read,mint) {
  if(!M.isKey(mint))throw Error("Enter the token mint address on Solana.");
  let a;
  try { [a]=await read([mint]); } catch { throw Error("Could not read the raise mint from Solana. Retry the check."); }
  return inspectQuote(mint,a);
}
// The release defines the accepted token program. Venue-specific limits
// below use raw amounts, independently of decimals, symbols and USD prices.
export function venueIssue(venue,{quoteMint,quoteTokenProgram,mint,soft,hard,pool,poolBps,binStep=100,protocol=false}) {
  if(!M.isKey(quoteMint))return "Check the raise mint first.";
  if(String(mint)===quoteMint)return "Use different mints for the sale and the raise.";
  if(![2,3,4,5].includes(venue))return "No custom raise program on this venue.";
  if(quoteTokenProgram===String(L.TOKEN_2022) && venue!==4)
    return "Choose Lean AMM v2 for this Token-2022 mint. This venue’s Fair Launch program requires a classic SPL quote.";
  const bps=BigInt(poolBps??9500);
  if(!soft || bps<1n || bps>9500n)return null;
  const min=L.quoteSoftMinimum({venue,quote:1,quoteMint,quoteTokenProgram,customQuote:true,poolBps:bps});
  if(soft<min)return "The soft cap must be at least "+min+" base units for this pool share.";
  if(venue===5 && pool){
    try {
      for(const raised of [soft,hard||soft])
        L.dlmmBin(binStep,pool,L.poolQuote({protocol,poolBps:bps},raised));
    } catch {return "The allocation or starting price is outside the selected DLMM bin range.";}
  }
  if(venue===2 && pool && pool*(soft*bps/10000n)<10201n)return "Insufficient initial liquidity for Raydium’s locked LP units.";
  return null;
}
