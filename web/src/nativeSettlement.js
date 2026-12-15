import { inspectV1 } from "./launchWire.js";
import { inspectQuote, quoteLabel, quotePolicy } from "./raiseToken.js";
import { reviewWallet, confirmPriority } from "./walletReview.js";
// Browser host for the two signed transactions. Only public evidence survives a
// reload. The signature of a separate, deterministic message never goes to RPC.
import { Keypair, PublicKey, VersionedTransaction } from "@solana/web3.js";
import { ed25519 } from "@noble/curves/ed25519";
import { openVenue4Journal } from "./venue4Journal.js";
import { nativeFeeSummary, nativePoolRows } from "./nativeFeeUI.js";
import { extensionRows, tokenWarnings } from "./creatorTokenUI.js";
import { encodeV2Fees } from "./ammV2Fees.js";
import { V2_GENESIS } from "./ammV2.js";
import { prepareVenue4Step } from "./venue4Client.js";
import { CLOCK, nativeRelease, verifyNative, phase, decode, NATIVE_AMM } from "./launchverify.js";
import { sha256, hex, b58encode, b58decode } from "./market.js";

const genesis = V2_GENESIS.mainnet;
const roles = ["pool", "position", "nft", "wsol"];
const assert = (ok, msg) => { if (!ok) throw new Error(msg); };
const same = (a,b) => a.length === b.length && a.every((v,i) => v === b[i]);
const journalKey = (program, launch, payer) => ["v4",genesis,program,launch,payer].join("/");
const pending = key => "launch.native.v1.pending." + key;
const receipt = checksum => "launch.native.v1.signature." + checksum;
const bytes = s => new TextEncoder().encode(s);
const signPrompt = (program, launch, payer) => bytes([
  "Lean Client | Fair Launch | mainnet | settlement recovery v1",
  "Derive local signing keys for this pool only. Keep this signature private.",
  "Genesis " + genesis, "Launch program " + program, "Sale " + launch, "Payer " + payer,
].join("\n"));

// Ed25519 signing must be repeatable for both transactions. Test it before
// spending any rent. The signed message cannot be a Solana transaction.
export async function recoverSigners({program, launch, payer}, signMessage, first) {
  const message = signPrompt(program, launch, payer);
  const sign = async () => {
    const sig = await signMessage(message.slice());
    assert(sig?.length === 64 && ed25519.verify(sig, message, new PublicKey(payer).toBytes()),
      "Your wallet must sign the exact recovery message with the connected account.");
    return sig.slice();
  };
  const secret = await sign();
  try {
    if (first) {
      const repeat = await sign();
      const stable = same(secret, repeat);
      repeat.fill(0);
      assert(stable, "This wallet does not produce repeatable signatures. No rent was spent.");
    }
    return Object.fromEntries(roles.map(role => {
      const seed = sha256(Uint8Array.from([...bytes("leanclient/venue4/1/" + role), ...secret]));
      const pair = Keypair.fromSeed(seed);
      seed.fill(0);
      return [role, pair];
    }));
  } finally { secret.fill(0); }
}

async function lookup(connection, signature) {
  const r = await connection.getSignatureStatuses([signature], {searchTransactionHistory:true});
  assert(r?.value?.length === 1, "Could not check the previous signature.");
  return r.value[0];
}

export async function reconcile(connection, previous, storage, key) {
  const marker = storage.getItem(pending(key));
  assert(!marker || previous, "A previous signature exists without its journal. Restore this site's records before continuing.");
  if (!previous) return;
  const signature = storage.getItem(receipt(previous.checksum));
  assert(marker !== previous.checksum || signature, "The last signature is missing. Restore this site's records before continuing.");
  if (!signature) return; // User cancelled. The SDK still enforces finalized expiry.
  assert(signature.length <= 88 && b58decode(signature).length === 64, "Damaged signature record.");
  const result = await lookup(connection, signature);
  if (result === null) {
    assert(await connection.getBlockHeight("finalized") > previous.lastValidBlockHeight,
      "Previous transaction may still land. Wait for finality and check again.");
    return;
  }
  assert(result.confirmationStatus === "finalized", "Previous transaction is still confirming. Check again in a moment.");
  if (!result.err) {
    assert(previous.stage === "prepare", "Finalize already landed. Refresh this sale.");
    return "prepared";
  }
}

// Verify the reviewed instructions and all signatures, including the fee payer. Never
// serialize wallet-generated recovery signatures, seeds or private keys.
export async function signStep(plan, payer, signers, signTransaction, options = {}) {
  const tx = plan.transaction;
  const info=plan.v1 ? inspectV1(plan.bytes) : null;
  const required = info ? info.signerKeys.map(String) : tx.message.staticAccountKeys.slice(0,tx.message.header.numRequiredSignatures).map(String);
  const expected = [payer, ...roles.filter(r => plan.stage === "prepare"
    ? r !== "wsol" || plan.quote.currency === "SOL" : r === "pool" || r === "position")
    .map(r => String(signers[r].publicKey))];
  assert(required[0] === payer && required.length === expected.length && expected.every(k => required.includes(k)),
    "Unexpected transaction signers.");
  const original = info ? plan.bytes : new VersionedTransaction(tx.message).serialize();
  const returned = await signTransaction(original.slice());
  const wire = await reviewWallet({original,returned,v1:!!info,payer:info ? info.signerKeys[0] : tx.message.staticAccountKeys[0],
    extra:Object.values(signers).filter(k => required.includes(String(k.publicKey))),
    tables:!info && plan.table ? [plan.table] : [], current:options.active || (()=>true),
    simulate:options.simulate, reviewFee:options.reviewFee});
  return {signature:b58encode((info?inspectV1(wire):VersionedTransaction.deserialize(wire)).signatures[0]), wire};
}

export async function sendStep({connection, journal, plan, signed, storage, active}) {
  const {signature, wire} = signed, r = plan.recovery;
  const key = receipt(r.checksum);
  const height = await connection.getBlockHeight("confirmed");
  assert(Number.isSafeInteger(height) && height <= r.lastValidBlockHeight, "The transaction expired. Check again after finality.");
  assert((await journal.load(plan.journalKey))?.checksum === r.checksum && !storage.getItem(key),
    "Another tab has changed this settlement. Check the sale again.");
  storage.setItem(key,signature);
  storage.setItem(pending(plan.journalKey),r.checksum);
  assert(storage.getItem(key) === signature && storage.getItem(pending(plan.journalKey)) === r.checksum, "Could not save the public transaction signature. Nothing was sent.");
  assert(active(), "The page or connected wallet changed. Nothing was sent.");
  try {
    const result = await connection.sendRawTransaction(wire, {skipPreflight:false, preflightCommitment:"confirmed", maxRetries:3});
    assert(result === signature, "Unexpected transaction signature.");
  } catch {
    throw new Error("Broadcast unconfirmed. Recheck the saved signature here before retrying. " + signature);
  }
  return signature;
}

export async function settlementAttempt(program, launch, payer) {
  const journal = await openVenue4Journal("mainnet");
  try {
    const previous = await journal.load(journalKey(program,launch,payer));
    if (!previous) return null;
    const signature = localStorage.getItem(receipt(previous.checksum));
    return {stage:previous.stage, signature:/^[1-9A-HJ-NP-Za-km-z]{80,88}$/.test(signature || "") ? signature : null};
  } finally { journal.close(); }
}

export async function settleNative({pin, read, r, payer, wallet, confirm, status, active, sleep, fmt}) {
  const program = r.program, launch = r.address;
  const release = nativeRelease(pin, program);
  const connection = wallet.connection();
  assert(wallet.canSignTransaction() && active(), "Connect a mainnet wallet with message and transaction signing.");
  const journal = await openVenue4Journal("mainnet");
  const key = journalKey(program, launch, payer);
  const facts = [["Fair Launch",launch], ["Mainnet payer",payer], ["Launch program",program]];
  try {
    status("Checking prior attempts, network and program builds…");
    const previous = await journal.load(key);
    const prepared = await reconcile(connection, previous, localStorage, key);
    const verified = await verifyNative({read, pin, program, quote:r.l.quote});
    assert(verified.program === program && verified.amm === NATIVE_AMM, "Unexpected AMM program.");
    const [start] = await read.finalized([launch]);
    const sale = start?.owner === program && decode(start.data,launch);
    assert(sale && sale.venue === 4 && phase({...sale,scheduled:true}, Math.floor(Date.now()/1000)) === "finalize" &&
      sale.mint === r.l.mint && sale.terms.lpDest === r.l.terms.lpDest && sale.terms.lpLock === r.l.terms.lpLock &&
      sale.quote === r.l.quote && sale.quoteVault === r.l.quoteVault && sale.quoteDecimals === r.l.quoteDecimals && sale.raised === r.l.raised, "Sale changed or settlement is unavailable. Refresh first.");
    assert(sale.customToken === r.l.customToken && sale.mintMode === r.l.mintMode,
      "Token policy changed. Refresh before settlement.");
    const fees = sale.terms.ammV2Fees;
    assert(!!fees === !!release.configurableFees && !!fees === !!r.l.terms.ammV2Fees &&
      (!fees || same(encodeV2Fees(fees), encodeV2Fees(r.l.terms.ammV2Fees))), "Pool terms changed. Refresh before settlement.");
    assert(active(), "Wallet or page changed.");
    if (!await confirm("Recover pool signers", [...facts,
      ["Message requests", previous ? "One" : "Two identical messages to check recovery"],
      ["Account rent", "Up to 0.015 SOL across both steps, plus network fees"]],
      "Keep the message signature private. Use the same wallet, browser and site for both steps. No funds move until you approve a separate transaction. If someone else finalizes first, you may lose preparation rent.")) return;
    const signers = await recoverSigners({program, launch, payer}, async message => {
      assert(active(), "Wallet or page changed.");
      return wallet.signMessage(message);
    }, !previous);
    status("Checking accounts and simulating the transaction…");
    const inputs = {payer,launch,tokenProgram:r.mint.tokenProgram,maxRentLamports:15_000_000n,
      ...Object.fromEntries(roles.map(k => [k,signers[k].publicKey]))};
    // One coherent, finalized RPC snapshot for the SDK. Cross-check every
    // account against the site's independent readers before simulating.
    const checked = Object.create(connection);
    checked.getMultipleAccountsInfoAndContext = async (keys, options) => {
      const addresses = keys.map(String);
      const [snapshot, quorum] = await Promise.all([
        connection.getMultipleAccountsInfoAndContext(keys, options), read.finalized(addresses)
      ]);
      assert(snapshot.value.length === addresses.length && quorum.length === addresses.length &&
        snapshot.value.every((a, i) => {
          const b = quorum[i];
          if (!a || !b) return a === b;
          return String(a.owner) === b.owner && BigInt(a.lamports) === b.lamports && a.executable === b.executable &&
            (addresses[i] === CLOCK || same(a.data,b.data)) &&
            (!sale.customToken || addresses[i] !== sale.mint || (r.mintData && same(a.data,r.mintData)));
        }), "Readers disagree on settlement accounts. Wait for finality and retry.");
      // Check the complete bank snapshot before the SDK journals an attempt.
      const qi=addresses.indexOf(r.l.quoteMint), ci=addresses.indexOf(CLOCK);
      if(r.l.extendedQuote && qi>=0 && ci>=0){
        const fresh=inspectQuote(r.l.quoteMint,quorum[qi],quorum[ci],true);
        assert(JSON.stringify(quotePolicy(fresh))===r.l.quoteFingerprint,
          "The raise token fee or hook changed. Refresh to review the new settings.");
      }
      return snapshot;
    };
    const plan = await prepareVenue4Step(checked, inputs, journal, release);
    const {stage, quote:q, recovery:record} = plan;
    assert(plan.journalKey === key && record.saleHash === hex(sha256(start.data)) &&
      (!prepared || stage === "finalize") && active(), "Settlement changed during preflight. Nothing was sent.");
    const prep = stage === "prepare", label = prep ? "1 of 2 · Prepare accounts" : "2 of 2 · Finalize pool";
    if(plan.finalizeRequiresV1 || plan.v1)assert(wallet.canSignV1?.(),"These pool settings require a Solana v1 wallet. Nothing was sent.");
    if(r.l.customQuote){
      assert(q.quoteMint===r.l.quoteMint && q.quoteTokenProgram===r.l.quoteTokenProgram && q.decimals===r.l.quoteDecimals,"Pool quote changed. Refresh the sale.");
      facts.push(["Pool quote mint",r.l.quoteMint]);
    }
    const amount = n => fmt(n, q.decimals, q.decimals) + " " + quoteLabel(r.l);
    if (!await confirm(label, [...facts, ["Pool",record.pool], ["Position NFT",record.nft], ["Recipient",q.lpDest],
      ["Liquidity",q.lpLock ? "Unlocked" : "Permanently locked under current AMM code"],
      ["Pool funding",amount(q.poolQuoteCredit ?? q.poolQuote) + " and " + fmt(q.poolCredit ?? q.poolTokens,r.l.decimals,r.l.decimals) + " tokens" +
        (r.creatorMint?.transferFee ? " after transfer tax" : "")],
      ...(r.l.quoteInfo?.transferHook?[["Raise hook",r.l.quoteInfo.transferHook]]:[]),
      ...(r.l.quoteInfo?.transferFee?[["Gross pool offer",amount(q.poolQuote)],["Raise token fee for pool funding",amount(q.poolQuote-q.poolQuoteCredit)]]:[]),
      ...(sale.customToken ? [["Mint authority",r.mint.mintAuthority || "None"], ...extensionRows(r.creatorMint,r.epoch),
        ["Token controls",tokenWarnings(r.creatorMint,sale.mintMode)]] : []),
      ["Trading fee",nativeFeeSummary(fees)], ...nativePoolRows(fees, quoteLabel(r.l), sale.terms.lpLock === 0),
      ["Fair Launch fee",amount(q.fee)],
      ...(r.l.protocol ? [["Protocol",amount(q.protocolQuoteCredit ?? q.protocolQuote)]] : []),
      ["Account rent this step",fmt(prep ? q.prepareRent : q.finalizeRent,9,9) + " SOL, plus network fees"]],
      prep ? "You fund the accounts. Return with this wallet and browser to finalize. A competing settlement or expired sale can strand this rent." :
        "Creates the pool and sends the position NFT. The AMM can be upgraded. Future code may change how locks work.")) return;
    assert(active(), "Wallet or page changed.");
    status("Waiting for your transaction signature…");
    const signed = await signStep(plan, payer, signers, wallet.signTransaction, {
      active, reviewFee:(fee,prior,upper)=>confirmPriority(confirm,fee,prior,upper),
      simulate:async tx=>{
        const result=await connection.simulateTransaction(tx,{commitment:"finalized",
          minContextSlot:plan.slot,sigVerify:false,replaceRecentBlockhash:false});
        assert(result?.value?.err === null,"Wallet checks failed settlement simulation. Nothing was sent.");
      }
    });
    assert(active(), "Wallet or page changed.");
    const signature = await sendStep({connection, journal, plan, signed, storage:localStorage, active});
    status("Waiting for finality. Saved transaction " + signature);
    for (let i=0; i<40; i++) {
      await sleep(1500);
      const result = await lookup(connection, signature);
      if (result?.confirmationStatus === "finalized") {
        assert(!result.err, "The transaction failed. Check the signature and sale before retrying.");
        return {stage,signature};
      }
    }
    throw new Error("Still waiting for finality. Reopen this sale to check the saved transaction. " + signature);
  } finally { journal.close(); }
}
