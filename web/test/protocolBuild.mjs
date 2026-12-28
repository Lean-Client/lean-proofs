import { test } from "node:test";
import assert from "node:assert/strict";
import { protocolBuild } from "../src/protocolBuild.js";

const program = "PhoeNiXZ8ByJGLkxNfZRnkUfjvmuYqLR89jjFHGqdXY";
const sha256 = "a1".repeat(32), other = "ba".repeat(32);
const query = {program, sha256, cluster:"mainnet-beta"};
const verified = {
  is_verified:true, is_closed:false, on_chain_hash:sha256, executable_hash:sha256,
  last_verified_at:"2024-12-12T13:23:28.496764", repo_url:"https://github.com/example/project"
};

test("a confirmed source build requires matching evidence for the selected mainnet deployment", async t => {
  let request;
  t.mock.method(globalThis, "fetch", async (url, options) => {
    request = {url, options};
    return Response.json(verified);
  });
  assert.deepEqual(await protocolBuild(query), {status:"verified"});
  assert.equal(request.url, "https://verify.osec.io/status/" + program);
  assert.equal(request.options.cache, "no-store");
  assert.equal(request.options.credentials, "omit");
  assert.equal(request.options.referrerPolicy, "no-referrer");
  assert.equal(request.options.redirect, "error");
  assert.ok(request.options.signal instanceof AbortSignal);
});

test("no request for invalid inputs, devnet or a cancelled read", async t => {
  const fetch = t.mock.method(globalThis, "fetch", async () => Response.json(verified));
  for (const patch of [{cluster:"devnet"}, {sha256:undefined}, {sha256:"0"}, {program:""},
    {program:"a".repeat(100)}, {program:"../other"}, {signal:AbortSignal.abort()}]) {
    assert.deepEqual(await protocolBuild({...query, ...patch}), {status:"unavailable"});
  }
  assert.equal(fetch.mock.callCount(), 0);
});

test("distinguish unavailable or stale data, missing builds and actual digest disagreement", async t => {
  let patch;
  t.mock.method(globalThis, "fetch", async () => Response.json({...verified, ...patch}));
  const expect = async (fields, status) => {
    patch = fields;
    assert.deepEqual(await protocolBuild(query), {status});
  };
  await expect({is_verified:false, executable_hash:"", on_chain_hash:"", last_verified_at:null, repo_url:""}, "unverified");
  await expect({is_verified:false, executable_hash:""}, "unverified");
  await expect({is_verified:false}, "unverified");
  await expect({is_verified:false, executable_hash:other}, "mismatch");
  for (const invalid of [
    {program_id:"11111111111111111111111111111111"}, {is_closed:true}, {is_verified:"true"},
    {on_chain_hash:other, executable_hash:other}, {is_verified:false, on_chain_hash:other},
    {executable_hash:""}, {is_verified:false, executable_hash:"bad"}, {executable_hash:other},
    {last_verified_at:null}, {repo_url:""}, {repo_url:"data:,abc"}
  ]) await expect(invalid, "unavailable");
});

test("failure, unexpected origin, oversized content and abort cannot produce a match", async t => {
  let response;
  t.mock.method(globalThis, "fetch", async () => response());
  for (const attempt of [
    () => { throw Error("unreachable"); },
    () => Response.json(verified, {status:429}),
    () => new Response(JSON.stringify(verified), {headers:{"Content-Type":"text/plain"}}),
    () => new Response("{", {headers:{"Content-Type":"application/json"}}),
    () => Object.defineProperty(Response.json(verified), "url", {value:"https://example.org/"}),
    () => Response.json({...verified, padding:"A".repeat(16384)}),
    () => Response.json(verified, {headers:{"Content-Length":"50000"}})
  ]) {
    response = attempt;
    assert.deepEqual(await protocolBuild(query), {status:"unavailable"});
  }
  const controller = new AbortController();
  response = () => { controller.abort(); return Response.json(verified); };
  assert.deepEqual(await protocolBuild({...query, signal:controller.signal}), {status:"unavailable"});
});
