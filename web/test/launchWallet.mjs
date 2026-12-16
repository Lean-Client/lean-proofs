import assert from "node:assert/strict";
import test from "node:test";
import {ed25519} from "@noble/curves/ed25519";
import {Keypair,SystemProgram,VersionedTransaction} from "@solana/web3.js";
import {prepareLaunch} from "../src/launchWallet.js";
import {inspectV1,V1_LOADED_BYTES} from "../src/launchWire.js";

const payer=Keypair.generate(), other=Keypair.generate(), blockhash=String(Keypair.generate().publicKey);
const feature={supportedTransactionVersions:[1,0,"legacy"]};
function setup(two=false) {
  const events=[];
  const instructions=[SystemProgram.transfer({fromPubkey:payer.publicKey,toPubkey:other.publicKey,lamports:1})];
  if(two)instructions.push(SystemProgram.transfer({fromPubkey:other.publicKey,toPubkey:payer.publicKey,lamports:1}));
  const request={payer:payer.publicKey,feature,instructions,extra:two?[other]:[],current:()=>true,
    connection:{getLatestBlockhash:async()=>({blockhash}),simulateTransaction:async(packet,options)=>{
      events.push("simulate");
      assert.deepEqual(options,{sigVerify:false,commitment:"confirmed"});
      assert(packet.serialize().length>64);
      return {value:{err:null}};
    }},
    sign:async bytes=>{
      events.push("wallet");
      if(bytes[0]===129){
        const a=inspectV1(bytes);
        assert(a.signatures.every(s=>!s.some(Boolean)));
        assert.equal(a.computeUnitLimit,1400000);
        assert.equal(a.loadedAccountsDataSizeLimit,V1_LOADED_BYTES);
        bytes.set(ed25519.sign(a.message,payer.secretKey.subarray(0,32)),a.message.length);
        return bytes;
      }
      const tx=VersionedTransaction.deserialize(bytes);
      assert(tx.signatures.every(s=>!s.some(Boolean)));
      tx.sign([payer]);
      return tx.serialize();
    }};
  return {request,events};
}

for(const two of [false,true]) for(const version of [1,0,"legacy"]) {
  test("simulate, wallet first, verify all signatures for "+version+" with "+(two?2:1)+" signer(s)",async()=>{
    const {request,events}=setup(two);
    if(version==="legacy")request.feature={supportedTransactionVersions:["legacy"]};
    request.preferV0=version===0;
    const wire=await prepareLaunch(request);
    const tx=version===1?inspectV1(wire):VersionedTransaction.deserialize(wire);
    if(version!==1)assert.equal(tx.version,version);
    const msg=version===1?tx.message:tx.message.serialize();
    for(const [i,s] of tx.signatures.entries())assert(ed25519.verify(s,msg,[payer,other][i].publicKey.toBytes()));
    assert.deepEqual(events,["simulate","wallet"]);
  });
}

test("a failed simulation never opens the wallet",async()=>{
  const {request,events}=setup();
  request.connection.simulateTransaction=async()=>({value:{err:"AccountNotFound"}});
  await assert.rejects(prepareLaunch(request),/rejected the simulation/);
  assert.deepEqual(events,[]);
});
test("a stale simulation refreshes only the unsigned packet and never retries a declined signature",async()=>{
  const {request,events}=setup();
  const fresh=String(other.publicKey);
  let reads=0;
  request.connection.getLatestBlockhash=async()=>({blockhash:++reads===1?blockhash:fresh});
  request.connection.simulateTransaction=async()=>({value:{err:reads===1?"BlockhashNotFound":null}});
  request.sign=async bytes=>{events.push(inspectV1(bytes).blockhash);throw Error("declined");};
  await assert.rejects(prepareLaunch(request),/declined/);
  assert.equal(reads,2);
  assert.deepEqual(events,[fresh]);
});
test("wallet edits and a changed account prevent co-signing",async()=>{
  for(const preferV0 of [false,true]){
    const {request,events}=setup(true);
    const sign=request.sign;
    await assert.rejects(prepareLaunch({...request,preferV0,sign:async wire=>{
      const bytes=await sign(wire);
      bytes[preferV0?1:inspectV1(bytes).message.length]^=1;
      return bytes;
    }}),/signature/);
    await assert.rejects(prepareLaunch({...request,preferV0,current:()=>!events.includes("wallet")}),/account changed/);
  }
});

import {ComputeBudgetProgram,PublicKey,TransactionInstruction,TransactionMessage} from "@solana/web3.js";
import {buildV1,stampV1} from "../src/launchWire.js";
import {LIGHTHOUSE} from "../src/market.js";

test("a combined mint and SPL announcement requests one v1 signature and fails before signing on hardware v0",async()=>{
  const {request,events}=setup(), mint=Keypair.generate();
  const create=(account,space)=>SystemProgram.createAccount({fromPubkey:payer.publicKey,
    newAccountPubkey:account.publicKey,space,lamports:1,programId:SystemProgram.programId});
  // Model two new accounts, token metadata, the launch parameters and the
  // separate quote vault and fee accounts, without a real program or RPC.
  const instruction=(count,bytes)=>new TransactionInstruction({
    programId:new PublicKey(Buffer.alloc(32,30)),data:Buffer.alloc(bytes),
    keys:Array.from({length:count},(_,i)=>({pubkey:new PublicKey(Buffer.alloc(32,1+i)),isSigner:false,isWritable:true}))
  });
  request.instructions=[create(mint,234),instruction(3,175),create(other,744),instruction(21,314)];
  request.extra=[mint,other];
  await assert.rejects(prepareLaunch({...request,preferV0:true}),/needs Solana v1/);
  await assert.rejects(prepareLaunch({...request,feature:{supportedTransactionVersions:[0]}}),/needs Solana v1/);
  assert.deepEqual(events,[]);
  const bytes=await prepareLaunch(request);
  const tx=inspectV1(bytes);
  assert(bytes.length>1232 && bytes.length<=4096);
  assert.equal(tx.instructions.length,4);
  assert.equal(tx.signerKeys.length,3);
  for(const [i,sig] of tx.signatures.entries())assert(ed25519.verify(sig,tx.message,tx.signerKeys[i].toBytes()));
  assert.deepEqual(events,["simulate","wallet"]);
});

function edited(request,version,{price=0,mutate,guard=9,block=blockhash}={}) {
  const assertions = new TransactionInstruction({
    programId:new PublicKey(LIGHTHOUSE),data:Buffer.from([guard,6,0,0]),
    keys:[{pubkey:other.publicKey,isWritable:false,isSigner:false}]
  });
  const instructions=[...request.instructions,assertions];
  mutate?.(instructions);
  if(version===1) {
    const bytes=stampV1(buildV1(payer.publicKey,instructions,price,1400000),block);
    const info=inspectV1(bytes);
    bytes.set(ed25519.sign(info.message,payer.secretKey.subarray(0,32)),info.message.length);
    return bytes;
  }
  if(price)instructions.unshift(ComputeBudgetProgram.setComputeUnitPrice({microLamports:price}),
    ComputeBudgetProgram.setComputeUnitLimit({units:1400000}));
  const msg=new TransactionMessage({payerKey:payer.publicKey,instructions,recentBlockhash:block}).compileToV0Message();
  const tx=new VersionedTransaction(msg);
  tx.sign([payer]);
  return tx.serialize();
}

for(const version of [0,1]) {
  const edit = (options={})=>{
    const {request,events}=setup(true);
    request.preferV0=version===0;
    request.sign=async()=>{events.push("wallet");return edited(request,version,options)};
    return {request,events};
  };
  test("v"+version+" wallet assertions survive re-simulation and local co-signing",async()=>{
    const {request,events}=edit({price:1000});
    const simulate=request.connection.simulateTransaction;
    request.connection.simulateTransaction=async(packet,options)=>{
      const tx=version===1?inspectV1(packet.serialize()):VersionedTransaction.deserialize(packet.serialize());
      assert(tx.signatures.every(s=>!s.some(Boolean)));
      return simulate(packet,options);
    };
    request.reviewFee=async(fee,prior)=>{events.push("fee");assert.equal(fee,1400n);assert.equal(prior,0n);return true;};
    const wire=await prepareLaunch(request);
    assert.deepEqual(events,["simulate","wallet","simulate","fee"]);
    const tx=version===1?inspectV1(wire):VersionedTransaction.deserialize(wire);
    assert(Buffer.from(wire).includes(new PublicKey(LIGHTHOUSE).toBuffer()));
    const message=version===1?tx.message:tx.message.serialize();
    tx.signatures.forEach((sig,i)=>assert(ed25519.verify(sig,message,[payer,other][i].publicKey.toBytes())));
  });
  test("v"+version+" reject changed transfers, authorities, accounts and unsupported guards",async()=>{
    for(const options of [
      {guard:1},{guard:11},{block:String(other.publicKey)},
      {mutate:ixs=>{ixs[0].data[4]^=1}},
      {mutate:ixs=>{ixs[0].keys.reverse()}},
      {mutate:ixs=>{ixs.push(ixs[0])}},
      {mutate:ixs=>{ixs.at(-1).keys[0].pubkey=Keypair.generate().publicKey}},
      {mutate:ixs=>{ixs[0].programId=Keypair.generate().publicKey}},
    ]) {
      const {request,events}=edit(options);
      await assert.rejects(prepareLaunch(request),/changed|Lighthouse/);
      assert.deepEqual(events,["simulate","wallet"]);
    }
  });
  test("v"+version+" fail closed on increased fee, failed second simulation or stale account",async()=>{
    const {request,events}=edit({price:1000});
    await assert.rejects(prepareLaunch(request),/not approved/);
    assert.deepEqual(events,["simulate","wallet","simulate"]);
    const second=edit();
    second.request.connection.simulateTransaction=async()=>({value:{err:second.events.includes("wallet")?"err":null}});
    await assert.rejects(prepareLaunch(second.request),/simulation/);
    const third=edit({price:1000});
    let active=true;
    third.request.current=()=>active;
    third.request.reviewFee=async()=>{active=false;return true;};
    await assert.rejects(prepareLaunch(third.request),/account changed/);
  });
}

import * as L from "../src/launch.js";
import {createAta} from "../src/market.js";

// Model an oversubscribed SOL launch. Four preconditions and two postconditions
// bracket the ATA creation (if needed) and the receipt payment.
function receiptRequest(version,kind="claim",change=()=>{}) {
  const {request,events}=setup();
  const program=Keypair.generate().publicKey,key=Keypair.generate().publicKey;
  const mint=Keypair.generate().publicKey,contributor=payer.publicKey;
  const [,bump]=L.authority(key,program);
  const base={program,L:{key,bump,mint,vault:Keypair.generate().publicKey,quote:0},receipt:other.publicKey,contributor};
  const payment=kind==="refund"?L.refund(base):L.claim({...base,tokenAccount:L.ata(contributor,mint)});
  const instructions=[payment];
  if(kind==="claim"){
    const ata=createAta({payer:String(contributor),owner:String(contributor),mint:String(mint),tokenProgram:String(L.TOKEN)});
    instructions.unshift(new TransactionInstruction({programId:new PublicKey(ata.programId),data:Buffer.from(ata.data),
      keys:ata.keys.map(k=>({...k,pubkey:new PublicKey(k.pubkey)}))}));
  }
  const guard=(index,tag=6)=>new TransactionInstruction({programId:new PublicKey(LIGHTHOUSE),data:Buffer.from([tag,4,0,0]),
    keys:[{pubkey:payment.keys[index].pubkey,isWritable:false,isSigner:false}]});
  const fresh=String(Keypair.generate().publicKey);
  const signed=request.sign;
  let result;
  Object.assign(request,{instructions,receiptProgram:String(program),feature:{supportedTransactionVersions:[version]},
    sign:async()=>{
      const edited=kind==="refund"?[payment]:[guard(4,10),guard(1),guard(0),guard(3),...instructions,guard(2),guard(3,10)];
      change(payment,edited);
      const input=new TransactionMessage({payerKey:contributor,instructions:edited,recentBlockhash:fresh});
      const wire=version===1?stampV1(buildV1(contributor,edited,0,1400000),fresh):
        new VersionedTransaction(version===0?input.compileToV0Message():input.compileToLegacyMessage()).serialize();
      result=await signed(wire);
      return result;
    }});
  const simulate=request.connection.simulateTransaction;
  request.connection.simulateTransaction=async(packet,options)=>{
    const bytes=packet.serialize(),tx=version===1?inspectV1(bytes):VersionedTransaction.deserialize(bytes);
    assert(tx.signatures.every(sig=>!sig.some(Boolean)));
    assert.equal(version===1?tx.blockhash:tx.message.recentBlockhash,result?fresh:blockhash);
    if(result) {
      const message=b=>version===1?inspectV1(b).message:VersionedTransaction.deserialize(b).message.serialize();
      assert.deepEqual(message(bytes),message(result));
    }
    return simulate(packet,options);
  };
  return {request,events,result:()=>result};
}
for(const version of ["legacy",0,1]){
  for(const kind of ["claim","existing ATA","refund"])test(version+" "+kind+" rechecks a refreshed hash and preserves all wallet checks",async()=>{
    const {request,events,result}=receiptRequest(version,kind);
    const wire=await prepareLaunch(request);
    assert.deepEqual(wire,result());
    assert.deepEqual(events,["simulate","wallet","simulate"]);
  });
  test(version+" refreshed hash cannot hide altered payments, authority, permissions or an invalid blockhash",async()=>{
    for(const change of [
      ix=>{ix.keys[3].pubkey=Keypair.generate().publicKey},
      ix=>{ix.keys[5].isWritable=true},
      ix=>{ix.data[0]=7},
      (ix,all)=>{all.push(ix)},
    ]){
      const {request,events}=receiptRequest(version,"claim",change);
      await assert.rejects(prepareLaunch(request),/changed/);
      assert.deepEqual(events,["simulate","wallet"]);
    }
    for(const receiptProgram of [undefined,String(other.publicKey)]){
      const {request}=receiptRequest(version);
      await assert.rejects(prepareLaunch({...request,receiptProgram}),/changed the blockhash/);
    }
    const {request,events}=receiptRequest(version);
    request.connection.simulateTransaction=async()=>({value:{err:events.includes("wallet")?"BlockhashNotFound":null}});
    await assert.rejects(prepareLaunch(request),/blockhash expired/);
    assert.deepEqual(events,["wallet"]);
  });
}

test("receipt simulation distinguishes fee payer and rent problems before and after signing",async()=>{
  for(const afterSign of [false,true])for(const [value,reason] of [
    [{err:"InvalidAccountForFee"},/SOL account/],
    [{err:"InsufficientFundsForFee"},/SOL for the network fee/],
    [{err:{InstructionError:[0,{Custom:1}]},logs:["Transfer: insufficient lamports 100, need 2039280"]},/account rent/],
    [{err:{InstructionError:[0,{Custom:1}]},logs:[]},afterSign?/failed simulation/:/custom program error/i],
  ]){
    const {request,events}=receiptRequest(1);
    request.connection.simulateTransaction=async()=>({value:afterSign&&!events.length?{err:null}:value});
    await assert.rejects(prepareLaunch(request),reason);
    assert.deepEqual(events,afterSign?["wallet"]:[]);
  }
});
