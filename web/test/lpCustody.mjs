// Local account fixtures only. The supplied bank is the only source of data.
import assert from "node:assert/strict";
import {addr,newWorld,setAccount,setProgram} from "../../server/test/world.mjs";
import {addLaunch} from "../../server/test/launchworld.mjs";
import {mintBytes,tokenAccountBytes} from "../../server/test/farmworld.mjs";
import * as M from "../src/market.js";
import * as L from "../src/launch.js";
import * as LV from "../src/launchverify.js";
import {custodyKeys,inspectCustody} from "../src/lpCustody.js";

export function fixture(damm,pinned,{so=Buffer.from("code"),announced=false}={}){
  const world=newWorld(), bank=world.accounts;
  const put=(address,owner,data)=>setAccount(world,address,{owner,lamports:1,data});
  const program=addr("sale"),controller=addr("controller"),mint=addr("NFT mint");
  const clock=Buffer.alloc(40);
  clock.writeBigUInt64LE(200n);
  clock.writeBigInt64LE(BigInt(Math.floor(Date.now()/1000)),32);
  put(LV.CLOCK,"Sysvar1111111111111111111111111111111111111",clock);
  const stub=setProgram(world,controller,{so,pad:0});
  const pd=String(L.programData(controller));
  bank.get(controller).data.set(M.key(pd),4);
  bank.set(pd,bank.get(stub));
  const seed=Buffer.from(pinned?"router":"pool");
  const [recipient,bump]=M.findProgramAddress([seed],controller);
  const protocol=pinned?{program:controller,seed,destination:recipient,destBump:bump,hash:M.hex(M.sha256(so))}:null;
  const token=damm?M.TOKEN_2022:M.TOKEN, net=L.NETS.mainnet;
  const ata=M.ataAddress(recipient,mint,token);
  const now=clock.readBigInt64LE(32);
  const {launch:address,mint:base,auth}=addLaunch(world,{
    program,net,name:"demo",token:{name:"Demo",symbol:"D",decimals:6,spl:true},
    l:{venue:damm?3:4,protocol,lpToProtocol:pinned,terms:{lpLock:1,lpDest:recipient},
      ...(announced?{state:L.ANNOUNCED,announced:now-60n,start:now+86400n,end:now+172800n,deadline:now+259200n}:
        {state:L.FINALIZED,used:2000000000n,raised:2000000000n,lpKey:mint}),
      soft:1000000000n,hard:2000000000n,poolBps:9500,
      table:[{kind:1,amount:2000000000n},{kind:2,amount:1900000000n}]}});
  const sale=bank.get(address).data;
  const v=damm?L.dammVenue({net,L:L.decodeLaunch(sale,address),nftMint:mint}):null;
  const pool=damm?String(v.pool):addr("pool"),position=damm?String(v.position):addr("position");
  if(!announced)sale.set(M.key(pool),320);
  const p=Buffer.alloc(1024),q=Buffer.alloc(320);
  if(damm){
    p.write("f19a6d0411b16dbc","hex");
    q.write("aabc8fe47a40f7d0","hex");
    q.writeBigUInt64LE(1n,160);
    q.writeBigUInt64LE(19n,152);
  }else{
    if(!announced)sale.set(M.key(position),80);
    const [owner,bump]=L.authority(pool,LV.NATIVE_AMM);
    p.write("LEANAMM2");
    p.set([bump,6,9],8);
    for(const [i,k] of [[16,base],[48,M.NATIVE_MINT],[80,M.ataAddress(String(owner),base,M.TOKEN)],
      [112,M.ataAddress(String(owner),M.NATIVE_MINT,M.TOKEN)],[144,String(owner)],[392,auth]])p.set(M.key(k),i);
    p.writeBigUInt64LE(1900000000n,208);
    p.writeBigUInt64LE(1n,384);
    q.write("LEANPOS2");
    q.writeBigUInt64LE(1900000000n,72);
  }
  q.set(M.key(pool),8);
  q.set(M.key(mint),40);
  const venue=damm?net.damm:LV.NATIVE_AMM;
  if(!announced){
    put(pool,venue,p);
    put(position,venue,q);
    put(mint,token,mintBytes({supply:1n,decimals:0,extensions:damm?[[18,64]]:null}));
    put(ata,token,tokenAccountBytes({mint,owner:recipient,amount:1n,token2022:damm}));
  }
  const l=LV.decode(sale,address);
  if(!pinned)l.lpProgram={program:controller,destination:recipient,bump,seed:"pool"};
  const r={address,program,cluster:"mainnet-beta",l};
  return {r,bank,pd,recipient,position,mint,ata,pool};
}

for(const damm of [true,false])for(const pinned of [true,false]){
  const {r,bank,pd,recipient,position,mint,ata,pool}=fixture(damm,pinned);
  const snapshot=new Map(custodyKeys(r).map(k=>[k,bank.get(k)??null]));
  const inspect=()=>inspectCustody(r,snapshot);
  const expected=damm?String((1n<<64n)+19n):"1900000000";
  assert.deepEqual(inspect(),{venue:damm?"damm-v2":"lean-v2",position,mint,ata,pool,recipient,
    permanent:"0",vesting:"0",unlocked:expected,units:expected,openingUnits:damm?null:expected,atLeastOpening:damm?null:true});
  for(const k of snapshot.keys()){
    const incomplete=new Map(snapshot);
    incomplete.delete(k);
    assert.equal(inspectCustody(r,incomplete),null);
  }
  const reject=(k,patch)=>{
    const a=snapshot.get(k);
    snapshot.set(k,{...a,...patch});
    assert.equal(inspect(),null,k);
    snapshot.set(k,a);
  };
  const flip=(k,i)=>{
    const data=Buffer.from(snapshot.get(k).data);
    data[i]^=1;
    reject(k,{data});
  };
  reject(recipient,{executable:false,owner:M.TOKEN,data:Buffer.alloc(355)});
  reject(recipient,{executable:false,owner:M.TOKEN_2022,data:Buffer.alloc(355)});
  for(const k of [r.address,pool,position,mint,ata])reject(k,{owner:addr("wrong owner")});
  for(const i of [0,32,64,72,108,109,121,129])flip(ata,i);
  for(const i of [0,36,44,45,46])flip(mint,i);
  for(const i of [0,8,40])flip(position,i);
  for(const i of [11,16,320,644,712])flip(r.address,i);
  flip(pool,0);
  flip(pd,12);
  if(pinned)flip(pd,45);
  if(damm){
    reject(mint,{data:mintBytes({decimals:0,supply:1n,extensions:[[12,32]]})}); // permanent delegate
    const m=snapshot.get(mint).data, orig=Buffer.from(m);
    m.writeUInt32LE(1,0);m.set(M.key(L.NETS.mainnet.dammAuth),4);
    m.writeUInt32LE(1,46);m.set(M.key(pool),50);
    assert.equal(inspect()?.mint,mint);
    flip(mint,4);flip(mint,50);
    snapshot.get(mint).data=orig;
    flip(ata,166);
    snapshot.get(position).data.fill(0,152,200);
  }else{
    for(const i of [8,16,48,80,112,144,392])flip(pool,i);
    snapshot.get(position).data.writeBigUInt64LE(1880000000n,72);
    assert.equal(inspect().atLeastOpening,false);
    snapshot.get(position).data.fill(0,72,96);
  }
  assert.equal(inspect(),null,"A position NFT can outlive its liquidity");
  for(const other of [{...r,cluster:"devnet"},{...r,l:{...r.l,state:L.ANNOUNCED}},{...r,l:{...r.l,venue:2}}]){
    assert.deepEqual(custodyKeys(other),[]);
    assert.equal(inspectCustody(other,snapshot),null);
  }
}
console.log("LP custody: synthetic Lean v2 and DAMM v2, pinned and unpinned, malformed and missing accounts passed");
