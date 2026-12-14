import assert from "node:assert/strict";
import * as M from "../src/market.js";
import {DEV,devMarket,devnetDeployment} from "../src/devnet.js";
import {pinnedMarket,checkConfig} from "../src/verify.js";

const pin=pinnedMarket({devnet:devMarket},"devnet",{});
assert.equal(pin.market,DEV.market);
const terms={...pin,kind:M.SOL,programId:DEV.market,buildHash:null,
  statementHash:"6600c57edf5e8d73b16f1daf474a775e62d864848d2880a49b0dc144d005d6f7",
  envHash:DEV.digest.slice(7)};
const bounty="86xktBHQMaTHjsvyLEMibH1vnBeZuPoB9NaEeokDJ5WL";
assert.equal(M.canonicalBounty(terms).address,bounty);
const args={...terms,bounty,sponsor:DEV.mint,canonical:true};
const post=M.post(args);
assert.equal(post.data.length,140);
assert.equal(post.keys.length,4);
assert.throws(()=>M.post({...args,bounty:DEV.config}));
assert.notEqual(M.canonicalBounty({...terms,config:DEV.mint}).address,bounty);
assert.equal(M.post({...args,config:DEV.mint}).keys.length,5);
assert.throws(()=>checkConfig(pin,{owner:DEV.market,data:new Uint8Array(224)}));
const api={cluster:DEV.cluster,market_program:DEV.market,config:DEV.config,checker:DEV.checker,
  lean_mint:DEV.mint,receipt_key:DEV.receipt,checking:"open",devnet:{version:1},delay:60,reveal_window:300,
  refuse_after:600,environments:[{name:DEV.environment,digest:DEV.digest,env_hash:terms.envHash}]};
assert.ok(devnetDeployment(api));
for(const field of Object.keys(api)) assert.ok(!devnetDeployment({...api,[field]:null}),field);
assert.ok(!devnetDeployment({...api,archived:true}));
assert.ok(!devnetDeployment({...api,cluster:"mainnet-beta"}));
console.log("Devnet market pins and deployed v2 format passed");
