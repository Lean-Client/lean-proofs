// Offline browser integration test. Point LEAN_LAUNCH_NATIVE at the replay checkout
// with the pinned mainnet artifacts in build/ and tests/fixtures/. Bundle the web
// SDK unmodified and exercise the real public journal with mock wallet and RPC.
// No wallet extension or network connection is used.
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { readFileSync } from "node:fs";
import { runInNewContext } from "node:vm";
import { newWorld, addr, setProgram, setAccount } from "../../server/test/world.mjs";
import { tokenAccountBytes,mintBytes } from "../../server/test/farmworld.mjs";
import { addLaunch } from "../../server/test/launchworld.mjs";
import * as L from "../src/launch.js";
import {CREATOR_TABLE,creatorAddresses} from "../src/ammV2.js";
import {FIXED_V2_FEES} from "../src/ammV2Fees.js";
import * as LV from "../src/launchverify.js";
import * as M from "../src/market.js";
const {chromium}=await import(process.env.PLAYWRIGHT_CORE || "playwright-core");
const root=process.env.LEAN_LAUNCH_NATIVE, window={};
if (!root) throw Error("Set LEAN_LAUNCH_NATIVE to your replay checkout.");
const web=fileURLToPath(new URL("../", import.meta.url));
runInNewContext(readFileSync(web+"config.js","utf8"),{window});
const cluster="mainnet-beta", net=LV.scheduledNet(), pins=window.LPM.launches[cluster].scheduled;
const entry=`
import {Keypair,VersionedTransaction,PublicKey} from "@solana/web3.js";
import {ed25519} from "@noble/curves/ed25519";
import {Buffer} from "buffer";
import {settleNative,recoverSigners} from "./src/nativeSettlement.js";
import * as M from "./src/market.js";
import * as L from "./src/launch.js";
import * as LV from "./src/launchverify.js";
import { V2_GENESIS } from "./src/ammV2.js";
globalThis.Buffer=Buffer;
window.go=async ({accounts,launch,program,pins,instant,custom})=>{
 const pin=LV.pinnedLaunches({"mainnet-beta":{scheduled:pins}},"mainnet-beta");
 const me=Keypair.generate(), payer=String(me.publicKey);
 const ledger=new Map(accounts.map(([k,v])=>[k,{...v,data:Buffer.from(v.data,"base64"),lamports:BigInt(v.lamports)}]));
 const read=async keys=>keys.map(k=>ledger.get(String(k))||null);
 read.finalized=read;read.genesisHash=async()=>V2_GENESIS.mainnet;
 const rent=n=>(128+n)*2575;
 const put=(k,o,data,lamports=rent(data.length))=>ledger.set(String(k),{owner:String(o),executable:false,data,lamports:BigInt(lamports)});
 put(payer,M.SYSTEM,Buffer.alloc(0),100000000);
 let slot=1000,probe=0,broadcast=0;
 const lookup=key=>{const a=ledger.get(String(key));return !a?null:{...a,owner:new PublicKey(a.owner),lamports:Number(a.lamports)};};
 const connection={
   getGenesisHash:read.genesisHash,getAccountInfoAndContext:async key=>({context:{slot},value:lookup(key)}),
   getLatestBlockhashAndContext:async()=>({context:{slot},value:{blockhash:String(Keypair.generate().publicKey),lastValidBlockHeight:slot+110}}),
   getMultipleAccountsInfoAndContext:async keys=>({context:{slot},value:keys.map(lookup)}),
   getMinimumBalanceForRentExemption:async n=>rent(n),
   getBlockHeight:async()=>slot,simulateTransaction:async()=>{probe++;return {context:{slot},value:{err:null}};},
   sendRawTransaction:async wire=>{broadcast++;const signed=VersionedTransaction.deserialize(wire);return M.b58encode(signed.signatures[0]);},
   getSignatureStatuses:async()=>({value:[{confirmationStatus:"finalized",err:null}]}),
 };
 const signMessage=async bytes=>ed25519.sign(bytes,me.secretKey.slice(0,32));
 const wallet={canSignTransaction:()=>true,connection:()=>connection,signMessage,signTransaction:async raw=>{
    const tx=VersionedTransaction.deserialize(raw);tx.sign([me]);return tx.serialize();
 }};
 const r=await LV.readLaunch({pin,read,address:launch});
 if (!!r.l.instant!==instant || !!r.l.customSplit!==custom) throw Error("wrong sale release or token split");
 // These configurable sales were already announced with output-token fees.
 // Both signing requests must still run under their recorded mode 0.
 if ((instant || custom) && r.l.terms.ammV2Fees?.mode!==0) throw Error("existing fee policy changed");
 if (instant) {
   // The record must contain absolute times, even for immediate openings.
   const d=ledger.get(launch).data;
   for (const [offset,value] of [[184,0],[192,r.l.start+86399],[200,r.l.deadline-1]]) {
     const prior=d.readBigUInt64LE(offset);
     d.writeBigUInt64LE(BigInt(value),offset);
     const [bad]=await LV.readLaunches({pin,read,addresses:[launch]});
     if(!bad.error) throw Error("invalid instant window accepted");
     d.writeBigUInt64LE(prior,offset);
   }
 }
 const run=()=>settleNative({pin,read,r,payer,wallet,active:()=>true,status:()=>{},sleep:async()=>{},fmt:String,confirm:async(title,rows)=>{
    if(title!=="Recover pool signers" && r.l.extendedQuote && !rows.some(([label])=>label==="Raise token fee for pool funding"))
      throw Error("missing transfer fee review");
    return true;
 }});
 const initial=await run();
 if(initial.stage!=="prepare")throw Error("step 1");
 const signers=await recoverSigners({launch,payer,program},signMessage,false);
 const key=r=>signers[r].publicKey;
 const token=(k,owner,mint,native=false)=>{
   const d=Buffer.alloc(165);d.set(new PublicKey(mint).toBytes());d.set(new PublicKey(owner).toBytes(),32);d[108]=1;
   if(native){d[109]=1;d.writeBigUInt64LE(BigInt(rent(165)),113);}
   put(k,L.TOKEN,d);
 };
 const [auth]=L.authority(launch,program),[ammAuth]=L.authority(key("pool"),LV.NATIVE_AMM);
 const d=Buffer.alloc(82);d[0]=1;d[45]=1;d.set(ammAuth.toBytes(),4);
 put(key("pool"),LV.NATIVE_AMM,Buffer.alloc(1024));put(key("position"),LV.NATIVE_AMM,Buffer.alloc(320));put(key("nft"),L.TOKEN,d);
 for (const owner of [auth,r.l.terms.lpDest])token(L.ata(owner,key("nft")),owner,key("nft"));
 if (!r.l.quote)token(key("wsol"),auth,L.NATIVE_MINT,true);
 slot+=5;ledger.get(LV.CLOCK).data.writeBigUInt64LE(BigInt(slot));
 if(r.l.extendedQuote) {
   const mint=ledger.get(r.l.quoteMint).data;
   const bps=mint.readUInt16LE(276);
   mint.writeUInt16LE(bps+1,276);
   try{await run();throw Error("stale fee accepted");}
   catch(e){if(!e.message.includes("raise token fee or hook changed"))throw e;}
   mint.writeUInt16LE(bps,276);
 }
 const finish=await run();
 if(finish.stage!=="finalize"||probe!==2||broadcast!==2)throw Error("step 2");
 return "passed both wallet requests, simulations and persisted signatures";
};`;
const browser=await chromium.launch({args:["--disable-dev-shm-usage"]});
try {
const source=(await build({stdin:{contents:entry,resolveDir:web},write:false,bundle:true,format:"esm",define:{global:"globalThis"}})).outputFiles[0].text;
const tab=await browser.newPage({serviceWorkers:"block"});
await tab.route("**/*",r=>r.request().url().endsWith("f.js")?r.fulfill({contentType:"text/javascript",body:source}):r.fulfill({contentType:"text/html",body:'<script type="module" src="/f.js"></script>'}));
await tab.goto("https://example.test/");await tab.waitForFunction(()=>!!window.go);
for(const mode of ["legacy","split","immediate","short-notice","quote","extended"]) for(const quote of [0,1]) for(const limited of [false,true]){
 const extended=mode==="extended",spl=mode==="quote"||extended; if(spl && !quote) continue;
 const qmint=spl?"JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN":net.usdc;
 const instant=spl||mode==="immediate"||mode==="short-notice", creator=mode!=="legacy", custom=spl||mode==="split"||mode==="immediate";
 const w=newWorld(), now=Math.floor(Date.now()/1000),program=creator?pins[extended?"extendedQuote":spl?"quote":instant?"instant":"split"].ammV2Fees.program:(limited?pins.capped:pins).ammV2.program;
 const end=now-50,start=instant?end-86400:now-1000,announced=instant?start-(mode==="short-notice"?900:0):now-100000;
 const loader=(program,so,pad=0)=>{
    const old=setProgram(w,program,{so,pad}), pd=String(L.programData(program));
    w.accounts.get(program).data.set(M.key(pd),4);w.accounts.set(pd,w.accounts.get(old));
 };
 loader(program,readFileSync(root+"/build/lean_launch_"+(extended?"extended_quote_creator":spl?"quote_creator":instant?"instant_creator":creator?"split_creator":"amm_v2"+(limited?"_capped":""))+".so"));
 const amm=readFileSync(root+"/tests/fixtures/lean_amm_v2.so");loader(LV.NATIVE_AMM,amm,amm.length);
 const account=(key,owner,data)=>setAccount(w,key,{owner,data,lamports:10000000});
 const clock=Buffer.alloc(40);clock.writeBigUInt64LE(1000n,0);clock.writeBigInt64LE(BigInt(now),32);
 account(LV.CLOCK,"Sysvar1111111111111111111111111111111111111",clock);
 account(qmint,M.TOKEN,mintBytes({decimals:spl?8:6,supply:123456789000n}));
 for(const owner of [net.treasury,net.buyback]){
   account(owner,M.SYSTEM,Buffer.alloc(0));
   account(M.ataAddress(owner,qmint,M.TOKEN),M.TOKEN,tokenAccountBytes({owner,mint:qmint,amount:1n}));
 }
 const table=creator?creatorAddresses():L.altAddresses(L.NETS.mainnet), lut=Buffer.alloc(56+table.length*32);
 lut.writeUInt32LE(1);lut.writeBigUInt64LE((1n<<64n)-1n,4);
 table.forEach((pk,i)=>lut.set(pk.toBytes(),56+32*i));
 account(creator?CREATOR_TABLE:L.ALTS.mainnet,"AddressLookupTab1e1111111111111111111111111",lut);
 const sale=addLaunch(w,{program,net,name:mode,usdc:quote?qmint:null,token:{spl:true,name:"Test",symbol:"T",decimals:6},
    l:{venue:4,terms:{lpLock:0,fill:1,...(creator?{ammV2Fees:FIXED_V2_FEES}:{})},announced,start,end,deadline:end+172800,
       soft:10000000n,hard:50000000n,raised:50000000n,open:1,poolBps:9500,table:[{kind:1,amount:custom?13000000000n:10000000000n},{kind:2,amount:custom?6500000000n:9500000000n}]}});
 if (spl) w.accounts.get(sale.launch).data[13]=8;
 if(extended){
   const hook=addr("browser raise hook"),tp=M.TOKEN_2022;
   const meta=Buffer.alloc(346);
   meta.set(w.accounts.get(qmint).data);
   meta[165]=1;meta[166]=1;meta[168]=108;
   meta.writeBigUInt64LE(1000000000n,268);meta.writeUInt16LE(150,276);
   meta[278]=14;meta[280]=64;meta.set(M.key(hook),314);
   account(qmint,tp,meta);
   setAccount(w,hook,{owner:M.SYSTEM,executable:true,lamports:1000000,data:Buffer.alloc(0)});
   const typed=d=>Buffer.concat([d.subarray(0,165),Buffer.from([2,7,0,0,0,2,0,8,0]),Buffer.alloc(8),Buffer.from([15,0,1,0,0])]);
   const vault=w.accounts.get(M.b58encode(w.accounts.get(sale.launch).data.slice(80,112)));
   vault.owner=tp;vault.data=typed(vault.data);
   for(const owner of [net.treasury,net.buyback])
     account(M.ataAddress(owner,qmint,tp),tp,typed(tokenAccountBytes({owner,mint:qmint,amount:1n})));
 }
 if (limited) w.accounts.get(sale.launch).data.writeUInt32LE(50000000,356);
 const accounts=[...w.accounts].map(([k,a])=>[k,{...a,data:a.data.toString('base64'),lamports:String(a.lamports)}]);
 console.log(mode,spl?"SPL":quote?"USDC":"SOL",limited?"capped":"regular",await tab.evaluate(data=>window.go(data),{accounts,program,pins,launch:sale.launch,instant,custom}));
}
} finally {await browser.close()}
