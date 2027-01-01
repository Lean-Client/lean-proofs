import assert from "node:assert/strict";
import {addr} from "../../server/test/world.mjs";
import {mintBytes,tokenAccountBytes} from "../../server/test/farmworld.mjs";
import {launchBytes} from "../../server/test/launchworld.mjs";
import {V2_GENESIS} from "../src/ammV2.js";
import {holderSample} from "../src/launchHolderSample.js";
import * as L from "../src/launch.js";
import * as LV from "../src/launchverify.js";
import * as M from "../src/market.js";

const [address,program,mint,vault,launcher,pool,holder,other,delegate]=
  ["launch","release","mint","vault","launcher","pool","holder","other","delegate"].map(addr);
const [auth,bump]=L.authority(address,program);
const now=Math.floor(Date.now()/1000);
function make(tokenProgram=M.TOKEN_2022){
  const token2022=tokenProgram===M.TOKEN_2022, rows=[], accounts=new Map();
  const set=(id,owner,data)=>{accounts.set(id,{owner,data,executable:false});return data;};
  const sale=set(address,program,launchBytes({bump,decimals:6,venue:4,state:L.FINALIZED,
    launcher,mint,vault,pool,terms:{lpDest:launcher},hard:50n,raised:30n}));
  const state={slot:999,rank:998,network:V2_GENESIS.mainnet};
  const clock=set(LV.CLOCK,"Sysvar1111111111111111111111111111111111111",Buffer.alloc(40));
  clock.writeBigUInt64LE(999n);clock.writeBigInt64LE(BigInt(now),32);
  const snapshot={slot:997,r:{address,program,auth:String(auth),l:LV.decode(sale,address),mint:{tokenProgram}}};
  const info=set(mint,tokenProgram,mintBytes({supply:10000n,decimals:6,freezeAuthority:launcher,
    extensions:token2022?[[12,32]]:null}));
  if(token2022)info.set(M.key(delegate),170);
  const [owner,b]=M.findProgramAddress([Buffer.from("auth"),M.key(pool)],LV.NATIVE_AMM);
  const poolVault=M.ataAddress(owner,mint,tokenProgram), pd=set(pool,LV.NATIVE_AMM,Buffer.alloc(1024));
  pd.write("LEANAMM2");pd[8]=b;pd.set(M.key(mint),16);pd.set(M.key(poolVault),80);pd.set(M.key(owner),144);
  const add=(id,owner,amount)=>{
    // Ignore the ranking's balance hints and inspect the fresh base units.
    rows.push({address:id,amount:"100000000000000000"});
    return set(id,tokenProgram,tokenAccountBytes({mint,owner,amount,token2022}));
  };
  add(poolVault,owner,4300n);
  add(vault,String(auth),3000n);
  add(addr("second"),holder,500n);
  const d=add(addr("first"),holder,700n);
  d[108]=2;d.writeUInt32LE(1,72);d.set(M.key(delegate),76);d.writeBigUInt64LE(5n,121);
  add(addr("creator"),launcher,300n);
  add(addr("third"),other,1100n);
  async function rpc(method,args){
    if(method==="getGenesisHash")return state.network;
    if(method==="getTokenLargestAccounts"){
      assert.deepEqual(args,[mint,{commitment:"finalized"}]);
      return {context:{slot:state.rank},value:rows};
    }
    assert.equal(method,"getMultipleAccounts");
    assert.deepEqual(args[1],{minContextSlot:Math.max(snapshot.slot,state.rank),commitment:"finalized",encoding:"base64"});
    return {context:{slot:state.slot},value:args[0].map(k=>{
      const a=accounts.get(k);
      return a?{...a,data:[a.data.toString("base64"),"base64"]}:null;
    })};
  }
  return {run:()=>holderSample(snapshot,rpc),state,accounts,clock,rows,info,sale,pd,d,add,poolVault};
}

for(const token of [M.TOKEN_2022,M.TOKEN]){
  const fixture=make(token);
  const s=await fixture.run();
  assert.equal(s.status,"sample");
  assert.equal(s.slot,999);
  assert.equal(s.ranking_slot,998);
  assert.equal(s.accounts,6);
  assert.equal(s.owners.length,5);
  assert.deepEqual(s.owners[0].roles,["pool_vault"]);
  assert.deepEqual(s.owners[1].roles,["launch_escrow"]);
  assert.equal(s.sampled_bps,9900);
  assert.equal(s.largest_owner_bps,4300);
  assert.equal(s.largest_unclassified_bps,1200);
  assert.equal(s.creator_bps,300);
  assert.equal(s.owners[2].owner,holder);
  assert.equal(s.owners[2].accounts,2);
  assert.equal(s.owners[2].token_accounts[1].delegate,delegate);
  assert.equal(s.owners[2].token_accounts[1].frozen,true);
  assert.equal(s.transfer_controls.permanent_delegate,token===M.TOKEN?null:delegate);
  assert.equal(s.transfer_controls.freeze_authority,launcher);
  assert.doesNotThrow(()=>JSON.stringify(s));
  fixture.pd[80]^=1;
  assert.equal((await fixture.run()).largest_unclassified_bps,4300);
  fixture.rows.splice(4,1);
  assert.equal((await fixture.run()).creator_bps,null);
}
const many=make();
for(let i=0;i<14;i++)many.add(addr("acct"+i),addr("holder"+i),1n);
const ten=await many.run();
assert.equal(ten.accounts,20);
assert.equal(ten.owners.length,10);
assert.equal(ten.sampled_owners,19);
many.add(addr("extra"),other,1n);
assert.equal((await many.run()).status,"unknown");
for(const corrupt of [
  x=>x.state.network=V2_GENESIS.devnet, x=>x.state.slot=997,
  x=>x.state.rank=70,x=>x.clock.writeBigUInt64LE(1111n),
  x=>x.clock.writeBigInt64LE(BigInt(now-180),32),x=>x.rows.push(x.rows[0]),
  x=>x.info.writeBigUInt64LE(50n,36),x=>x.info[45]=0,
  x=>x.d[0]^=1,x=>x.d[108]=0,x=>x.d[165]=1,x=>x.d[72]=2,
  x=>x.sale[112]^=1,x=>x.accounts.get(vault).owner=M.TOKEN,
  x=>x.accounts.delete(x.poolVault),x=>x.accounts.get(vault).executable=true
]){
  const fixture=make();
  corrupt(fixture);
  const sample=await fixture.run();
  assert.equal(sample.status,"unknown",String(corrupt));
  assert.equal(sample.largest_owner_bps,null);
  assert.deepEqual(sample.owners,[]);
}
let fetched=false;
const pending=await holderSample({r:{l:{venue:6},mint:{pending:true}}},()=>{fetched=true;});
assert.equal(pending.status,"pending");
assert.equal(fetched,false);
console.log("Finalized holder samples, owner grouping, partial coverage, token controls and invalid reads passed");
