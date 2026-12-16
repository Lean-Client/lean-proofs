import { reviewWallet } from "./walletReview.js";
import { ComputeBudgetProgram, TransactionMessage, VersionedTransaction } from "@solana/web3.js";
import { buildV1, inspectV1, stampV1 } from "./launchWire.js";

const ensure=(ok,msg)=>{ if(!ok)throw Error(msg); };
const stale="The account changed. Review the transaction again.";
export const supportsV1 = feature => Array.from(feature?.supportedTransactionVersions || []).some(v=>v===1 || v==="1");

function checkReceiptFunds(value) {
  const error=value?.err;
  if (!error) return;
  if (error==="InvalidAccountForFee")
    throw Error("Solana can’t use the connected account to pay the network fee. Check your wallet’s SOL account. Nothing was sent.");
  if (error==="InsufficientFundsForFee")
    throw Error("The connected wallet needs SOL for the network fee before it can collect this receipt. Nothing was sent.");
  const logs=Array.isArray(value.logs)?value.logs:[];
  if (error.InsufficientFundsForRent || (error.InstructionError?.[1]?.Custom===1 &&
    logs.some(line=>/^Transfer: insufficient lamports,? \d+, need \d+/.test(line)))) {
    throw Error("The wallet needs SOL for account rent and network fees before any tokens or SOL can be returned. Nothing was sent.");
  }
}

// The caller simulates and submits through the same configured mainnet RPC.
// The wallet always signs first, including when a new account must co-sign.
export async function prepareLaunch(request) {
  for(let attempt=0;attempt<2;attempt++){
    ensure(request.current(),stale);
    let recent;
    try {
      recent=await request.connection.getLatestBlockhash("confirmed");
    } catch {
      if (attempt) throw Error("Couldn’t get a fresh blockhash. Nothing was sent.");
    }
    if(recent?.blockhash) {
      const result=await simulateAndSign(request,recent.blockhash);
      if(result)return result;
    }
    if (!attempt)await new Promise(resolve=>setTimeout(resolve,450));
  }
  throw Error("Couldn’t simulate this transaction on Solana. Please retry. Nothing was sent.");
}

// A null result is possible only before requesting a signature.
async function simulateAndSign({payer,instructions,extra=[],alt,feature,connection,sign,current,reviewFee,receiptProgram,preferV0=false,progress=()=>{}},blockhash) {
  const budget=instructions.some(ix=>ix.programId.equals(ComputeBudgetProgram.programId));
  // Only the verified contributor claim/refund builders opt in. Settlement
  // and other sends rely on the blockhash they prepared before signing.
  const last=instructions.at(-1);
  const receipt=!!receiptProgram && !alt && !extra.length && String(last.programId)===receiptProgram &&
    [5,6,7,8].includes(last.data[0]) && last.keys[2]?.pubkey.equals(payer);
  const v1=!preferV0 && !alt && !budget && supportsV1(feature);
  let packet, bytes, keys, message;
  if (v1) {
    bytes=stampV1(buildV1(payer,instructions,0,1_400_000),blockhash);
    const info=inspectV1(bytes);
    keys=info.signerKeys;
    message=info.message;
    packet={message,serialize:()=>bytes};
  } else {
    const input=new TransactionMessage({payerKey:payer,recentBlockhash:blockhash,instructions});
    const versions=Array.from(feature?.supportedTransactionVersions||[]);
    const legacy=!alt && (versions.length===0 || !versions.some(v=>v===0 || v==="0")) && versions.every(v=>v==="legacy");
    packet=new VersionedTransaction(legacy ? input.compileToLegacyMessage() : input.compileToV0Message(alt?[alt]:[]));
    keys=packet.message.staticAccountKeys.slice(0,packet.message.header.numRequiredSignatures);
    try { bytes=packet.serialize(); } catch { bytes=null; }
    ensure(bytes && bytes.length<=1232, "This transaction needs Solana v1. Use a wallet that supports v1 with hardware wallet mode off. Nothing was sent.");
  }
  ensure(keys[0].equals(payer) && keys.length===extra.length+1 &&
    keys.slice(1).every(k=>extra.some(s=>s.publicKey.equals(k))),"Unexpected signer list. Nothing was sent.");
  ensure(current(),stale);
  let result;
  try { result=await connection.simulateTransaction(packet,{sigVerify:false,commitment:"confirmed"}); }
  catch { return null; }
  if (result?.value?.err === "BlockhashNotFound")return null;
  if (result?.value?.err !== null) {
    if (receipt) checkReceiptFunds(result?.value);
    const error=result?.value?.err;
    const code=error?.InstructionError?.[1]?.Custom;
    if (Number.isInteger(code)) throw Error("Simulation failed. Custom program error: 0x"+code.toString(16));
    if (/insufficient/i.test(JSON.stringify(error))) throw Error("Insufficient SOL for network fees or account rent. Nothing was sent.");
    throw Error("Solana rejected the simulation. Refresh the sale and check your receipt. Nothing was sent.");
  }
  ensure(current(),stale);
  progress();
  const out=await sign(Uint8Array.from(bytes));
  ensure(current(),stale);
  return reviewWallet({original:bytes,returned:out,v1,extra,payer,tables:alt?[alt]:[],current,reviewFee,receipt,
    simulate:async probe=>{
      let check;
      try { check=await connection.simulateTransaction(probe,{sigVerify:false,commitment:"confirmed"}); }
      catch { throw Error("Unable to recheck the wallet’s changes. Nothing was sent."); }
      ensure(check?.value?.err !== "BlockhashNotFound","The wallet’s blockhash expired or is too new. Wait a few seconds and retry. Nothing was sent.");
      if (receipt) checkReceiptFunds(check?.value);
      ensure(check?.value?.err === null,"The transaction with wallet checks failed simulation. Nothing was sent.");
    }});
}
