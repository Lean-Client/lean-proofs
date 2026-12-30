// Offline only. No RPC traffic, external accounts or executable fixtures.
import {test} from 'node:test';
import assert from 'node:assert/strict';
import {rpcReader} from '../src/verify.js';
import {b58encode, SYSTEM} from '../src/market.js';
import {V2_GENESIS} from '../src/ammV2.js';

const clock = 'SysvarC1ock11111111111111111111111111111111';
const owner = 'Sysvar1111111111111111111111111111111111111';
const keys = Array.from({length:32}, (_,i)=>b58encode(new Uint8Array(32).fill(i+1)));
const account = (data,program=SYSTEM)=>({owner:program, executable:false, lamports:9,
  space:data.length, data:[data.toString('base64'),'base64']});
function fixture(change=()=>{},min=2) {
  const nodes = ['node-one','node-two'],calls=[];
  const read = rpcReader(nodes,async(url,init)=>{
    const {id,method,params} = JSON.parse(init.body);
    calls.push({url,method,params});
    const slot = 10000 + nodes.indexOf(url);
    const bytes = Buffer.alloc(40);
    bytes.writeBigUInt64LE(BigInt(slot));
    bytes.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
    const result = method==='getGenesisHash' ? V2_GENESIS.mainnet : {
      context:{slot},value:params[0].map(key=>key===clock ? account(bytes,owner) :
        key===keys[1] ? null : account(Buffer.from([1,2,3,4])))
    };
    const reply = {id,jsonrpc:'2.0',result};
    if (url===nodes[1]) change(reply,method,url);
    return Response.json(reply);
  },{min,retryMs:0});
  return {read,calls};
}

test('LP bank reads up to 32 unique keys including Clock in a single finalized request per node',async()=>{
  const {read,calls}=fixture();
  const list=[clock,...keys.slice(0,31)];
  const {accounts,slot}=await read.lpBank(list);
  assert.equal(slot,10000);
  assert.equal(accounts.size,32);
  assert.equal(accounts.get(keys[1]),null);
  assert.deepEqual(accounts.get(keys[0]),{owner:SYSTEM,lamports:9n,executable:false,data:Uint8Array.of(1,2,3,4)});
  assert.equal(new DataView(accounts.get(clock).data.buffer).getBigUint64(0,true),BigInt(slot));
  assert.equal(calls.length,4);
  for (const url of ['node-one','node-two']) {
    const requests=calls.filter(c=>c.url===url);
    assert.deepEqual(requests.map(c=>c.method),['getGenesisHash','getMultipleAccounts']);
    assert.deepEqual(requests[1].params,[list,{encoding:'base64',commitment:'finalized'}]);
  }
  assert.equal(read.last,undefined);
});

test('Clock is added and duplicates coalesced, invalid or oversized lists never call RPC',async()=>{
  const {read,calls}=fixture();
  for(const list of [keys,[...keys,clock],[clock,'bad'],[null],[],null,new Array(3)])
    await assert.rejects(read.lpBank(list));
  assert.equal(calls.length,0);
  assert.deepEqual([...((await read.lpBank([keys[0],keys[0]])).accounts.keys())],[clock,keys[0]]);
});

test('rejects stale, contradictory and malformed finalized responses',async()=>{
  for(const change of [
    r=>r.context.slot++, r=>r.context.slot=0, r=>r.value.pop(), r=>r.value[0]=null,
    r=>r.value[0].owner=SYSTEM, r=>r.value[0].executable=true,
    r=>{const b=Buffer.from(r.value[0].data[0],'base64');b.fill(0,32);r.value[0].data[0]=b.toString('base64');},
    r=>r.value[1]=null, r=>r.value[1].owner='unknown', r=>r.value[1].executable=1,
    r=>r.value[1].space++, r=>r.value[1].lamports=-1, r=>r.value[1].lamports=Number.MAX_SAFE_INTEGER+1,
    r=>r.value[1].data[1]='base58', r=>r.value[1].data[0]+='\n', r=>r.value[1].data[0]='!!!!',
    r=>r.value[1].data[0]='AQIDBQ==', r=>r.value[1].owner=keys[5], r=>r.value[1].executable=true
  ]) {
    const {read}=fixture((reply,m)=>{if(m==='getMultipleAccounts')change(reply.result);});
    await assert.rejects(read.lpBank([keys[0]]),/finalized mainnet snapshot/);
  }
});

test('honors minimum consensus, refuses wrong genesis and never forwards RPC diagnostics',async()=>{
  const offline = (r,m,url)=>{throw Error('private diagnostic '+url);};
  await assert.rejects(fixture(offline).read.lpBank([keys[0]]),e=>!/(private|node-two)/.test(e.message));
  assert.equal((await fixture(offline,1).read.lpBank([keys[0]])).slot,10000);
  const {read,calls}=fixture((r,m)=>{if(m==='getGenesisHash') r.result='devnet';},1);
  await assert.rejects(read.lpBank([keys[0]]));
  assert.equal(calls.filter(c=>c.url==='node-two').length,1);
});

test('a capped reader must corroborate the complete bank including every group and clock',async()=>{
  const list=keys.slice(0,14);
  for(const mode of ['match','disagree','offline','both capped']){
    const read=rpcReader(['a','b'],async(url,init)=>{
      const {id,method,params}=JSON.parse(init.body);
      if(method==='getGenesisHash')return Response.json({jsonrpc:'2.0',id,result:V2_GENESIS.mainnet});
      const batch=params[0];
      if((url==='b'||mode==='both capped') && batch.length>10)return new Response(null,{status:403});
      if(url==='b'&&mode==='offline'&&batch.includes(keys[13]))throw Error('offline');
      const bytes=Buffer.alloc(40);
      bytes.writeBigUInt64LE(1000n);bytes.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
      const value=batch.map(k=>k===clock ? account(bytes,owner) :
        account(Buffer.from([url==='b'&&k===keys[13]&&mode==='disagree'?0:1])));
      return Response.json({id,jsonrpc:'2.0',result:{context:{slot:1000},value}});
    });
    if(mode==='match')assert.equal((await read.lpBank(list)).accounts.size,15);
    else await assert.rejects(read.lpBank(list));
  }
});
