// A symbol is never a payment instruction. Unknown mints use a shortened
// address. Only exact, on-chain mint identities can receive a familiar name.
import * as L from "./launch.js";
import * as M from "./market.js";
import {inspectCreatorMint,netAmount} from "./creatorToken.js";
import {hookKeys,resolveHook} from "./creatorHook.js";

const CLOCK="SysvarC1ock11111111111111111111111111111111";
const u64max=(1n<<64n)-1n;
export function quoteNet(sale,gross){
  return netAmount(gross,sale?.quoteInfo?.transferFee,sale?.quoteInfo?.epoch);
}
// Smallest gross debit that covers this many net base units. Transfer fees
// round up on each transfer separately and have a per-transfer maximum.
export function quoteGross(sale,net) {
  if(!sale?.quoteInfo?.transferFee || !net)return net;
  let a=net,b=u64max;
  if (quoteNet(sale,b)<net)return null;
  while(a<b){
    const m=(a+b)>>1n;
    if(quoteNet(sale,m)>=net)b=m;
    else a=m+1n;
  }
  return a;
}
export function quotePolicy(info){
  if(!info)return null;
  const f=info.transferFee;
  const rate=r=>({epoch:String(r.epoch),basis_points:r.bps,max_base_units:String(r.maxFee)});
  return {mint_authority:info.mintAuthority,freeze_authority:info.freezeAuthority,
    transfer_hook:info.transferHook,hook_authority:info.transferHookAuthority,
    transfer_fee:f?{current:rate(info.epoch>=f.newer.epoch?f.newer:f.older),next:info.epoch<f.newer.epoch?rate(f.newer):null,
      update_authority:f.authority,withdraw_authority:f.withdrawAuthority}:null};
}
export function quoteWarnings(info){
  if(!info)return [];
  const f=quotePolicy(info).transfer_fee;
  return [
    ...(info.canMint?["The raise token issuer can increase supply."]:[]),
    ...(info.canFreeze?["The issuer can freeze the raise vault and block settlement or refunds."]:[]),
    ...(info.transferHook?["The raise token’s transfer hook can reject deposits, pool funding and refunds."]:[]),
    ...(info.transferHookAuthority?["The raise token’s hook authority can change its transfer rules."]:[]),
    ...(f?["The raise token charges up to "+(f.current.basis_points/100)+"% per transfer, capped at "+f.current.max_base_units+" base units. Caps and receipts use the amount credited after fees. Refunds, excess and pool funding can incur another fee."]:[]),
    ...(f?.next?["The next transfer fee is "+(f.next.basis_points/100)+"% from epoch "+f.next.epoch+", capped at "+f.next.max_base_units+" base units."]:[]),
    ...(f?.update_authority?["The raise token fee authority can change future fees."]:[])
  ];
}
export function quoteEpoch(clock) {
  if(clock?.owner!=="Sysvar1111111111111111111111111111111111111" || clock.data.length!==40)
    throw Error("Unable to verify the current transfer fee epoch. Retry the mint check.");
  return new DataView(clock.data.buffer,clock.data.byteOffset,clock.data.byteLength).getBigUint64(16,true);
}
export function quoteAtaSize(info){
  return info?.quoteTokenProgram===String(L.TOKEN_2022) ? 170+(info.extensions.includes(14)?5:0)+(info.transferFee?12:0) : 165;
}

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
export function inspectQuote(mint,a,clock,extended=false) {
  if(!M.isKey(mint))throw Error("Enter the token mint address on Solana.");
  if(mint===String(L.NATIVE_MINT))throw Error("Choose SOL to raise in native SOL and pair with wrapped SOL.");
  if(!a)throw Error("Mint not found on mainnet. Check the address.");
  const quoteTokenProgram=String(a.owner);
  const is2022=quoteTokenProgram===String(L.TOKEN_2022);
  let controls,decimals,extendedQuote=false;
  try{
    controls=inspectCreatorMint(a.data);
    extendedQuote=is2022 && (extended || controls.extensions.some(t=>t===1||t===14));
    decimals=L.quoteMintDecimals(mint,a,{extendedQuote});
  }catch{
    if(controls?.permanentDelegate)throw Error("This mint has a permanent delegate that can move tokens out of escrow. Choose a different raise token.");
    throw Error(is2022 ?
      "Unsupported Token-2022 raise mint. Check its metadata, transfer fee and transfer hook extensions." :
      "This address is not an initialized SPL mint.");
  }
  const {mintAuthority,freezeAuthority,transferHook,transferHookAuthority,transferFee,extensions}=controls;
  return {mint,decimals,quoteTokenProgram,name:quoteName(mint),canFreeze:!!freezeAuthority,canMint:!!mintAuthority,
    mintAuthority,freezeAuthority,transferHook,transferHookAuthority,transferFee,extensions,extendedQuote,
    epoch:transferFee?quoteEpoch(clock):null};
}
export async function readQuote(read,mint) {
  if(!M.isKey(mint))throw Error("Enter the token mint address on Solana.");
  let a,clock;
  try { [a,clock]=await read([mint,CLOCK]); } catch { throw Error("Could not read the raise mint from Solana. Retry the check."); }
  const info=inspectQuote(mint,a,clock);
  if(info.transferHook){
    const [program,list]=await read(hookKeys(info.transferHook,mint).map(String));
    if(!program?.executable || (list && (list.executable || String(list.owner)!==info.transferHook)))
      throw Error("The raise token’s transfer hook program or account list could not be verified.");
    // Validate the manifest and seed types now. Real account derivation and
    // privilege checks run again with each actual transfer and gross amount.
    resolveHook({hook:info.transferHook,source:mint,mint,destination:mint,authority:mint,amount:1n,
      read:k=>String(k)===info.transferHook?program:list});
  }
  return info;
}
// The release defines the accepted token program. Venue-specific limits
// below use raw amounts, independently of decimals, symbols and USD prices.
export function venueIssue(venue,{quoteMint,quoteTokenProgram,quoteInfo,mint,soft,hard,pool,poolBps,binStep=100,protocol=false}) {
  if(!M.isKey(quoteMint))return "Check the raise mint first.";
  if(String(mint)===quoteMint)return "Use different mints for the sale and the raise.";
  if(![2,3,4,5].includes(venue))return "No custom raise program on this venue.";
  if(quoteTokenProgram===String(L.TOKEN_2022) && venue!==4)
    return "Choose Lean AMM v2 for this Token-2022 mint. This venue’s Fair Launch program requires a classic SPL quote.";
  const bps=BigInt(poolBps??9500);
  if(!soft || bps<1n || bps>9500n)return null;
  const min=L.quoteSoftMinimum({venue,quote:1,quoteMint,quoteTokenProgram,customQuote:true,poolBps:bps});
  if(soft<min)return "The soft cap must be at least "+min+" base units for this pool share.";
  if(quoteInfo?.transferFee){
    const credit=quoteNet({quoteInfo},L.poolQuote({protocol,poolBps:bps},soft));
    if(!credit)return "The raise token fee would leave the pool empty at the soft cap. Increase the minimum or use another token.";
  }
  if(venue===5 && pool){
    try {
      for(const raised of [soft,hard||soft])
        L.dlmmBin(binStep,pool,L.poolQuote({protocol,poolBps:bps},raised));
    } catch {return "The allocation or starting price is outside the selected DLMM bin range.";}
  }
  if(venue===2 && pool && pool*(soft*bps/10000n)<10201n)return "Insufficient initial liquidity for Raydium’s locked LP units.";
  return null;
}
