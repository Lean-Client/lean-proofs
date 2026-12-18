import { Buffer } from "buffer";
import { ed25519 } from "@noble/curves/ed25519";
import { ComputeBudgetProgram, VersionedTransaction } from "@solana/web3.js";
import * as M from "./market.js";

export class WalletPolicyError extends Error {}
function requireThat(value, message) {
  if (!value) throw new WalletPolicyError(message);
}

// Only the wallet adjustments below may reach the caller's second simulation.
// Both callers still check the session and require approval for added fees.
const budgetProgram=ComputeBudgetProgram.programId.toBase58();
const changedTerms="The wallet changed the bounty instructions, accounts or deposit. Nothing was sent.";
const invalidBudget="The wallet returned unsupported or duplicate Solana fee instructions. Nothing was sent.";
const invalidSigned="The wallet returned an unreadable transaction. Reconnect the wallet and try again. Nothing was sent.";

// Compare resolved accounts and instructions, so recompiling a message may
// reorder static keys, but cannot change a privilege, destination or amount.
// Both a funded Post and a bound Submit have their bounty as the second
// account of the first application instruction. No other wallet edits may
// introduce accounts beyond the two read-only instruction programs.
function walletDetails(m,kind) {
  const keys=m.staticAccountKeys.map(String);
  const name=i=>{
    requireThat(keys[i]!==undefined,changedTerms);
    return keys[i];
  };
  const roles=keys.map((key,i)=>[key,m.isAccountSigner(i),m.isAccountWritable(i)]);
  const calls=[], guards=[], seen=new Set();
  let price=0n, limit;
  for (const ix of m.compiledInstructions) {
    const program=name(ix.programIdIndex);
    if (program===M.LIGHTHOUSE) {
      guards.push([ix.data,ix.accountKeyIndexes.map(name)]);
      continue;
    }
    if (program!==budgetProgram) {
      calls.push([program,ix.accountKeyIndexes.map(name),M.hex(ix.data)]);
      continue;
    }
    const data=Buffer.from(ix.data), tag=data[0];
    requireThat(!ix.accountKeyIndexes.length && !seen.has(tag) && [2,3,4].includes(tag) &&
      data.length===(tag===3 ? 9 : 5),invalidBudget);
    seen.add(tag);
    if (tag===2) {
      limit=data.readUInt32LE(1);
      requireThat(limit>0 && limit<=1400000,invalidBudget);
    }
    if (tag===3) price=data.readBigUInt64LE(1);
    if (tag===4) requireThat(data.readUInt32LE(1)>0 && data.readUInt32LE(1)<=67108864,invalidBudget);
  }
  requireThat(new Set(keys).size===keys.length,changedTerms);
  if (kind==="submit") {
    // checkedCommit reconstructed this exact bound Submit before signing.
    requireThat(calls.length===1 && calls[0][2].length===90 && calls[0][2].startsWith("03") &&
      calls[0][1].length===3 && calls[0][1][0]===keys[0] && calls[0][1][2]===keys[0],changedTerms);
  } else requireThat(kind==="fund" && calls.length===3,changedTerms);
  const budget=roles.find(([key])=>key===budgetProgram);
  requireThat(budget ? seen.size && !budget[1] && !budget[2] : !seen.size,invalidBudget);
  const light=roles.find(([key])=>key===M.LIGHTHOUSE);
  requireThat(light ? !light[1] && !light[2] && guards.length &&
    guards.every(([data,targets])=>M.fundingAssertion(data,targets,keys[0],calls[0][1][1])) : !guards.length,
    "The wallet added an unsupported Lighthouse instruction. Nothing was sent.");
  const accounts=roles.filter(([key])=>key!==budgetProgram && key!==M.LIGHTHOUSE).sort();
  // Without an explicit CU limit, use the network maximum as an upper
  // bound. Prices are micro-lamports per CU. Round up to whole lamports.
  const priority=(price*BigInt(limit??1400000)+999999n)/1000000n;
  return {terms:JSON.stringify([accounts,calls]),priority,upperBound:limit===undefined};
}

export function checkWalletEdits(original,bytes,payer,kind) {
  try {
    requireThat(bytes.length<=1232,invalidSigned);
    const signed=VersionedTransaction.deserialize(bytes), m=signed.message;
    requireThat(Buffer.from(bytes).equals(Buffer.from(signed.serialize())),invalidSigned);
    requireThat(m.version===0 && !m.addressTableLookups.length,"The wallet changed the transaction format or added a lookup table. Nothing was sent.");
    requireThat(m.header.numRequiredSignatures===1 && m.header.numReadonlySignedAccounts===0 &&
      signed.signatures.length===1 && String(m.staticAccountKeys[0])===payer,
      "The wallet changed the fee payer or signer list. Check the connected account. Nothing was sent.");
    requireThat(ed25519.verify(signed.signatures[0],m.serialize(),M.key(payer),{zip215:false}),
      "The signature did not verify for the connected wallet. Reconnect the signing account. Nothing was sent.");
    if (kind==="submit") requireThat(m.recentBlockhash===original.message.recentBlockhash,
      "The wallet changed the submission blockhash. Refresh the commitment. Nothing was sent.");
    const details=walletDetails(m,kind);
    requireThat(details.terms===walletDetails(original.message,kind).terms,changedTerms);
    return {...details,signature:M.b58encode(signed.signatures[0]),
      changed:!Buffer.from(original.message.serialize()).equals(Buffer.from(m.serialize())),
      unsigned:new VersionedTransaction(m)};
  } catch (e) {
    if (e instanceof WalletPolicyError) throw e;
    throw new WalletPolicyError(invalidSigned);
  }
}
