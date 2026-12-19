// Offline only. Run in a separate Node process so the simulated release never
// enters the browser build or the module cache of another test file.
import { test } from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { registerHooks } from "node:module";
import { addr, newWorld, setAccount, setProgram } from "../../server/test/world.mjs";
import { key, TOKEN_2022 } from "../src/market.js";

const program = addr("offline Pump launch program");
const so = Buffer.from("synthetic release for the offline Pump index test");
const release = { program, size:so.length, build:createHash("sha256").update(so).digest("hex"), revision:"a".repeat(40) };
const target = new URL("../src/pumpBuild.js", import.meta.url).href;
const hook = registerHooks({
  load(url, context, next) {
    if (url !== target) return next(url, context);
    return { format:"module", shortCircuit:true, source:"export const pumpBuild = " + JSON.stringify(release) + ";" };
  },
});
await import(target).finally(() => hook.deregister());
const [LV, { pumpProgram, pumpSourceFor }, { pumpAddresses, pumpQuote }, { buildLaunchIndex, previewGroup }, { launchTools }] =
  await Promise.all([import("../src/launchverify.js"), import("../src/pumpRead.js"), import("../src/pump.js"),
    import("../src/launchIndex.js"), import("../src/mcp.js")]);

const cluster = "mainnet-beta";
const pins = { [cluster]:{pump:true}, devnet:{ amm:{ program:addr("offline legacy release") } } };
const pin = LV.pinnedLaunches(pins, cluster);
const reader = world => async keys => keys.map(k => world.accounts.get(k) ?? null);

test("only the embedded release registers Pump on the selected cluster", async () => {
  const [main, dev] = LV.launchClusters(pins);
  assert.equal(pumpProgram(main), program);
  assert.equal(pumpProgram(dev), null);
  assert.equal(pumpProgram({ ...pin, cluster:"devnet" }), null);
  assert.equal(pin.programs[0].venue, 6);
  for (const patch of [{ size:so.length+1 }, { build:"0".repeat(64) }, { instant:false }, { scheduled:false }])
    assert.equal(pumpProgram({ ...pin, programs:[{ ...pin.programs[0], ...patch }] }), null);
  assert.throws(() => LV.pinnedLaunches({ [cluster]:{ pump:true, amm:{ program } } }, cluster), /Invalid Pump.fun release/);
  assert.equal(pumpProgram(await LV.deployed({ read:reader(newWorld()), pin })), null);
});

test("the gate requires the exact frozen program before any successful verification is cached", async () => {
  const world = newWorld(), read = reader(world), prog = pin.programs[0];
  const altered = Buffer.from(so);
  altered[0] ^= 1;
  for (const invalid of [{ so:altered }, { so, authority:addr("offline upgrade authority") }]) {
    setProgram(world, program, invalid);
    assert.equal(pumpSourceFor(pin, program, await LV.checkBuild({ read, prog })), null);
    await assert.rejects(LV.gate({ read, pin, program }), /not frozen and of its pinned build/);
  }
  setProgram(world, program, { so });
  assert.equal(pumpProgram(await LV.deployed({ read, pin })), program);
  await LV.gate({ read, pin, program });
  const facts = await LV.checkBuild({ read, prog });
  assert.equal(pumpSourceFor(pin, program, facts).revision, release.revision);
});

const address = addr("offline scheduled Pump sale"), launcher = addr("offline launcher");
const a = pumpAddresses(address, program);
const hard = 10_000_000_000n, name = "Offline fixture", symbol = "TEST";
function fixture() {
  const world = newWorld(), now = Math.floor(Date.now()/1000), start = now + 600, end = start + 86400;
  const clock = Buffer.alloc(40);
  clock.writeBigInt64LE(BigInt(now), 32);
  setAccount(world, LV.CLOCK, { owner:"Sysvar1111111111111111111111111111111111111", lamports:1, data:clock });
  setProgram(world, program, { so });
  // Construct the announced record independently of the decoder. There is
  // deliberately no mint, vault or curve until successful settlement.
  const d = Buffer.alloc(744);
  d.write("LLAUNCH1");
  d.set([a.bump, 0, 6, 1, 6, 9], 8);
  d.set(a.mint.toBytes(), 16);
  d.set(a.vault.toBytes(), 48);
  d.set(a.auth.toBytes(), 80);
  d.set(key(launcher), 112);
  [now, start, end, end+172800, 1_000_000_000n, hard].forEach((v,i) => d.writeBigUInt64LE(BigInt(v), 176+8*i));
  [name, symbol, "https://metadata.invalid/offline.json"].forEach((v,i) => {
    d[376+i] = v.length;
    d.write(v, [379,411,421][i]);
  });
  d[601] = a.mintBump;
  [1_073_000_000_000_000n, 30_000_000_000n, 793_100_000_000_000n, 1_000_000_000_000_000n, 195n, 30n]
    .forEach((v,i) => d.writeBigUInt64LE(v, 608+8*i));
  setAccount(world, address, { owner:program, lamports:10_000_000, data:d });
  return { world, read:reader(world), data:world.accounts.get(address).data };
}

test("a pending mint survives a public index round trip and fresh reads enforce the shown fill policy", async () => {
  const { read, data } = fixture();
  const index = await buildLaunchIndex(pin, [address], read);
  assert.deepEqual(index.preview.accounts.map(([k]) => k).sort(), [LV.CLOCK, address].sort());
  assert.deepEqual(index.preview.names, [[address, name, symbol]]);
  index.preview.names = [[address, "Spoofed label", "BAD"]];
  const group = await previewGroup(JSON.parse(JSON.stringify(index)), pin);
  assert.equal(group.preview, true);
  assert.equal(group.items.length, 1);
  const [row] = group.items;
  assert.equal(row.name.name, name);
  assert.equal(row.name.symbol, symbol);
  assert.equal(row.l.venue, 6);
  assert.equal(row.l.mint, String(a.mint));
  assert.equal(row.mint.pending, true);
  assert.equal(row.vault, null);
  assert.equal(row.l.tPresale, pumpQuote(row.l.pump, hard).tokens);
  assert.equal(LV.phase(row.l, row.now), "notice");
  LV.compare(await LV.readLaunch({ read, pin, address }), row.l);
  data[600] = 1;
  const changed = await LV.readLaunch({ read, pin, address });
  assert.throws(() => LV.compare(changed, row.l), /fill policy changed/);
});

test("a wrong mint, vault, authority or bump fails direct reads and cached previews", async () => {
  for (const offset of [16, 48, 80, 8, 601]) {
    const { read, data } = fixture();
    const index = await buildLaunchIndex(pin, [address], read);
    data[offset] ^= 1;
    await assert.rejects(LV.readLaunch({ read, pin, address }), /Invalid Pump.fun sale addresses/);
    assert.equal((await buildLaunchIndex(pin, [address], read)).preview, undefined);
    index.preview.accounts.find(([k]) => k === address)[3] = data.toString("base64");
    assert.equal(await previewGroup(index, pin), null);
  }
});

test("a settled record must link to its own Pump curve", async () => {
  const { world, read, data } = fixture();
  const { l, now } = await LV.readLaunch({ read, pin, address });
  const q = pumpQuote(l.pump, hard);
  data[11] = 2;
  [now-90000, now-86500, now-100, now-100+172800].forEach((v,i) => data.writeBigUInt64LE(BigInt(v), 176+8*i));
  data.writeBigUInt64LE(q.tokens, 224);
  data.writeBigUInt64LE(hard, 256);
  data.writeBigUInt64LE(1n, 264);
  data.writeBigUInt64LE(q.accepted, 272);
  data.writeBigUInt64LE(BigInt(now-5), 280);
  data.set(a.curve.toBytes(), 320);
  const mint = Buffer.alloc(82), vault = Buffer.alloc(165);
  mint.writeBigUInt64LE(l.pump.supply, 36);
  mint.set([6,1], 44);
  vault.set(a.mint.toBytes(), 0);
  vault.set(a.auth.toBytes(), 32);
  vault.writeBigUInt64LE(q.tokens, 64);
  vault[108] = 1;
  setAccount(world, String(a.mint), { owner:TOKEN_2022, lamports:1, data:mint });
  setAccount(world, String(a.vault), { owner:TOKEN_2022, lamports:1, data:vault });
  const settled = await LV.readLaunch({ read, pin, address });
  assert.equal(settled.l.pool, String(a.curve));
  assert.equal(settled.vault.amount, q.tokens);
  data[320] ^= 1;
  await assert.rejects(LV.readLaunch({ read, pin, address }), /Invalid Pump.fun sale addresses/);
});

test("launch tools advertise the release and return the pending sale through offline discovery", async () => {
  const { world } = fixture();
  const fetchFn = async (_url, { body }) => {
    const { id, method, params } = JSON.parse(body);
    let result;
    if (method === "getProgramAccounts") {
      assert.equal(params[0], program);
      result = [{ pubkey:address }];
    } else if (method === "getMultipleAccounts") {
      result = { context:{ slot:123 }, value:params[0].map(k => {
        const x = world.accounts.get(k);
        return x ? { owner:x.owner, executable:x.executable, lamports:Number(x.lamports), data:[x.data.toString("base64"), "base64"] } : null;
      }) };
    } else throw Error("Unexpected offline read method " + method);
    return new Response(JSON.stringify({ jsonrpc:"2.0", id, result }));
  };
  const tools = launchTools({ pins, verify:{ [cluster]:["https://offline.invalid"] }, fetchFn, allowCustomRpc:false });
  async function call(tool, args = {}) {
    const result = await tools.call(tool, { cluster, ...args });
    assert.ok(!result.isError, tool);
    return JSON.parse(result.content[0].text);
  }
  const about = await call("about");
  assert.equal(about.pump_fun.launch_program, program);
  assert.equal(about.pump_fun.venue_id, 6);
  assert.deepEqual(about.pump_fun.quotes, ["SOL"]);
  assert.equal(about.programs.find(p => p.venue === "pump_fun").wallet_caps, true);
  const checked = await call("check_presale", { presale:address });
  assert.equal(checked.token.mint_pending, true);
  assert.equal(checked.pump.creator, launcher);
  assert.equal(checked.pump.purchase_protocol_bps_including_block_zero_tax, 195);
  assert.equal(checked.pump.purchase_creator_bps, 30);
  assert.equal(checked.split.tokens_to_pool, "0");
  assert.equal(checked.split.tokens_to_team, "0");
  // A matching frozen launch program alone cannot verify the external deployment.
  const { programs:[build] } = await call("check_programs");
  assert.equal(build.frozen, true);
  assert.equal(build.bytes_match_build, true);
  assert.equal(build.settlement_dependency.verified, false);
  assert.equal(checked.settlement_dependency.verified, false);
  const { presales, launched, unreadable } = await tools.previewPresales();
  assert.equal(unreadable, 0);
  assert.equal(launched.length, 0);
  assert.equal(presales.length, 1);
  assert.equal(presales[0].presale, address);
  assert.equal(presales[0].venue, "pump_fun");
  assert.equal(presales[0].phase, "notice");
  assert.equal(presales[0].mint_pending, true);
  assert.equal(presales[0].name, name);
});
