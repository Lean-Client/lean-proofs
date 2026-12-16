// Compare the actual wallet message by account and instruction, including
// lookup-table addresses. Keep the wallet's checks on the wire throughout.
import { Buffer } from "buffer";
import { ed25519 } from "@noble/curves/ed25519";
import { VersionedTransaction } from "@solana/web3.js";
import { LIGHTHOUSE } from "./market.js";
import { inspectV1, V1_MAX_SIZE, V1_LOADED_BYTES } from "./launchWire.js";

const budget = "ComputeBudget111111111111111111111111111111";
const changed = "The wallet changed the instructions or account permissions. Nothing was sent.";
const check = (ok, reason = changed) => { if (!ok) throw Error(reason); };
const same = (a,b) => Buffer.from(a).equals(Buffer.from(b));

// Same assertion family as Lean AMM swaps. Disallow Lighthouse memory
// operations, unknown programs, new accounts, and any change of privileges.
function assertion(data, accounts) {
  const count = data[0] === 15 ? 0 : data[0] === 4 ? 2 :
    [2,3,5,6,7,8,9,10].includes(data[0]) ? 1 : -1;
  return data.length >= 4 && data.length <= 512 && data[1] <= 6 &&
    accounts.length === count && !accounts.some(a => a === budget || a === LIGHTHOUSE);
}

function describe(wire, v1, tables) {
  const info = v1 ? inspectV1(wire) : VersionedTransaction.deserialize(wire);
  const m = info.message;
  if (!v1) check(same(wire, info.serialize()));
  const message = v1 ? m : m.serialize();
  const keys = v1 ? info.accountKeys : m.getAccountKeys({addressLookupTableAccounts:tables});
  const names = Array.from({length:keys.length}, (_,i) => String(v1 ? keys[i] : keys.get(i)));
  const resolve = i => { check(names[i]); return names[i]; };
  const signerKeys = v1 ? info.signerKeys : m.staticAccountKeys.slice(0,m.header.numRequiredSignatures);
  check(names.length === new Set(names).size && signerKeys.length === info.signatures.length);
  const calls = [], roles = [], seen = new Set();
  let units = v1 ? info.computeUnitLimit : undefined, price = 0n, guards = 0;
  let heap = v1 ? info.heapSize : 32768;
  if (v1) check(units > 0 && units <= 1400000 && info.loadedAccountsDataSizeLimit > 0 &&
    info.loadedAccountsDataSizeLimit <= V1_LOADED_BYTES);
  for (const ix of v1 ? info.instructions : m.compiledInstructions) {
    const program = v1 ? String(ix.programId) : resolve(ix.programIdIndex);
    const accounts = v1 ? ix.keys.map(k => String(k.pubkey)) : Array.from(ix.accountKeyIndexes,resolve);
    const data = Buffer.from(ix.data);
    if (program === LIGHTHOUSE) {
      check(assertion(data,accounts), "Unsupported Lighthouse check (type " + data[0] +
        ", log " + data[1] + ", accounts " + accounts.length + "). Nothing was sent.");
      guards++;
    } else if (program === budget) {
      const tag = data[0];
      check(!v1 && !accounts.length && !seen.has(tag) && [1,2,3,4].includes(tag) && data.length === (tag === 3 ? 9 : 5));
      seen.add(tag);
      const n = data.readUInt32LE(1);
      if (tag === 1) { heap = n; check(heap >= 32768 && heap <= 262144 && heap % 1024 === 0); }
      if (tag === 2) { units = n; check(units > 0 && units <= 1400000); }
      if (tag === 3) price = data.readBigUInt64LE(1);
      if (tag === 4) check(n > 0 && n <= V1_LOADED_BYTES);
    } else calls.push([program,accounts,data.toString("hex")]);
  }
  for (const [i,key] of names.entries()) {
    const signer = i < signerKeys.length;
    const writable = v1 ? (signer ? i < signerKeys.length - wire[2] : i < names.length - wire[3]) : m.isAccountWritable(i);
    if (key === LIGHTHOUSE || key === budget)
      check(!signer && !writable && (key === LIGHTHOUSE ? guards : seen.size));
    else roles.push([key,signer,writable]);
  }
  const blockhash = v1 ? info.blockhash : m.recentBlockhash;
  const permissions = JSON.stringify([names[0],roles.sort(),v1 ? [] : m.addressTableLookups]);
  const terms = JSON.stringify(calls);
  const fee = v1 ? info.priorityFee : (price * BigInt(units ?? 1400000) + 999999n) / 1000000n;
  return {message,signerKeys,signatures:info.signatures,terms,permissions,heap,blockhash,guards,fee,units,version:v1 ? 1 : m.version};
}

export async function reviewWallet({original,returned,v1=false,extra=[],payer,tables=[],current,simulate,reviewFee,receipt=false}) {
  const wire = Uint8Array.from(returned);
  check(wire.length <= (v1 ? V1_MAX_SIZE : 1232), "Wallet checks exceed the transaction size limit. Nothing was sent.");
  const before = describe(original,v1,tables);
  const after = describe(wire,v1,tables);
  const {message,signatures,signerKeys} = after;
  check(before.version === after.version || (before.version === "legacy" && after.version === 0),
    "The wallet changed the transaction format. Nothing was sent.");
  check(!before.guards && before.terms === after.terms, "The wallet changed the transaction instructions. Nothing was sent.");
  check(before.permissions === after.permissions, "The wallet changed an account or its permissions. Nothing was sent.");
  check(before.heap === after.heap, "The wallet changed the program heap size. Nothing was sent.");
  // A refreshed hash changes the signed message and therefore always goes
  // through the exact, unsigned simulation below. Never substitute a hash.
  check(before.blockhash === after.blockhash || (receipt && !extra.length && !tables.length && signerKeys.length === 1),
    "The wallet changed the blockhash. Review the transaction again. Nothing was sent.");
  check(signerKeys[0].equals(payer) && signerKeys.length === extra.length+1 &&
    signerKeys.slice(1).every(key => extra.some(k => k.publicKey.equals(key))) &&
    signatures.slice(1).every(sig => !sig.some(Boolean)));
  check(ed25519.verify(signatures[0],message,payer.toBytes(),{zip215:false}),
    "The signature does not match the connected account. Nothing was sent.");
  const active = () => check(current(), "The account changed. Nothing was sent.");
  active();
  if (!same(before.message,message)) {
    check(simulate);
    // Never send a broadcastable transaction to a simulator.
    const probe = v1 ? {message:Uint8Array.from(message), serialize:() => {
      const bytes = wire.slice(); bytes.fill(0,message.length); return bytes;
    }} : new VersionedTransaction(VersionedTransaction.deserialize(wire).message);
    await simulate(probe);
    active();
    if (after.fee > before.fee) {
      check(reviewFee && await reviewFee(after.fee,before.fee,after.units == null),
        "The priority fee was not approved. Nothing was sent.");
      active();
    }
  }
  // v1 signatures follow the message. v0 / legacy signatures precede it.
  const start = v1 ? message.length : 1;
  for (let i=1; i<signerKeys.length; i++) {
    const key = extra.find(k => k.publicKey.equals(signerKeys[i]));
    wire.set(ed25519.sign(message,key.secretKey.subarray(0,32)), start + 64*i);
  }
  const final = describe(wire,v1,tables);
  check(same(message,final.message) && final.signatures.every((sig,i) =>
    ed25519.verify(sig,message,signerKeys[i].toBytes(),{zip215:false})), "A required signature is invalid. Nothing was sent.");
  return wire;
}

export function confirmPriority(confirm,fee,prior,upper) {
  const amount = n => (n/1000000000n) + "." + String(n%1000000000n).padStart(9,"0") + " SOL";
  return confirm("Send with this priority fee?", [
    ["Previous priority fee",amount(prior)],["Wallet priority fee",(upper ? "Up to " : "") + amount(fee)]
  ],"The wallet added a network fee. The reviewed instructions and recipients are unchanged.",{signed:true});
}
