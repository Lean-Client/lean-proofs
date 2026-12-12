// Offline only. Every request, including upstream errors, goes through this mock.
import { after, beforeEach, test } from "node:test";
import assert from "node:assert/strict";
import { crc32 } from "node:zlib";
import handler from "../api/project.js";

const HOST = "launch.leanclient.app";
const AMM = "https://lean-amm-api-production.up.railway.app";
const IPFS = "https://gateway.pinata.cloud/ipfs/";
const pin = { uri: IPFS + "Qm" + "a".repeat(44), image: IPFS + "bafybei" + "a".repeat(52) };
const root = AMM + "/m/abcdef0123456789";
const stored = ext => ({ uri: root + ".json", image: root + "." + ext });

// Tiny test images. Include lossy, lossless and animated WebP.
const png = "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAQAAAC1HAwCAAAAC0lEQVR42mNk+A8AAQUBAScY42YAAAAASUVORK5CYII=";
const jpeg = "/9j/4AAQSkZJRgABAQAAAAAAAAD/2wBDAAUDBAQEAwUEBAQFBQUGBwwIBwcHBw8LCwkMEQ8SEhEPERETFhwXExQaFRERGCEYGh0dHx8fExciJCIeJBweHx7/wAALCAABAAEBAREA/8QAFAABAAAAAAAAAAAAAAAAAAAACP/EABQQAQAAAAAAAAAAAAAAAAAAAAD/2gAIAQEAAD8AZb//2Q==";
const gif = "R0lGODlhAQABAIAAAAAAAP///ywAAAAAAQABAAACAUwAOw==";
const webp = "UklGRiIAAABXRUJQVlA4IBYAAAAwAQCdASoBAAEADsD+JaQAA3AAAAAA";
const lossless = "UklGRh4AAABXRUJQVlA4TBEAAAAvAAAAAAfQ//73v/+BiOh/AAA=";
const animated = "UklGRoYAAABXRUJQVlA4WAoAAAACAAAAAAAAAAAAQU5JTQYAAAD/////AABBTk1GKgAAAAAAAAAAAAAAAAAAAPQBAAJWUDhMEQAAAC8AAAAAB9D//ve//4GI6H8AAEFOTUYoAAAAAAAAAAAAAAAAAAAA9AEAAFZQOEwPAAAALwAAAAAHEP2P/gciov8BAA==";
const data = (type, encoded) => "data:image/" + type + ";base64," + encoded;
const project = { name: "Example", symbol: "EX", image: data("png", png) };
const empty = { description: "", website: "", twitter: "", telegram: "" };

const original = globalThis.fetch;
const calls = [];
let upstream;
globalThis.fetch = async (...args) => {
  calls.push(args);
  return upstream(...args);
};
after(() => { globalThis.fetch = original; });
beforeEach(() => {
  calls.length = 0;
  upstream = () => Response.json(pin);
});

let client = 0;
async function request(body = project, { ip = "198.51.100." + ++client, method = "POST", headers = {} } = {}) {
  const res = {
    headers: {},
    setHeader(k, v) { this.headers[k.toLowerCase()] = v; },
    status(code) { this.code = code; return this; },
    json(value) { this.value = value; },
  };
  await handler({
    method, body,
    headers: {
      host: HOST, origin: "https://" + HOST, "content-type": "application/json",
      "sec-fetch-site": "same-origin", "x-vercel-forwarded-for": ip, ...headers,
    },
  }, res);
  assert.equal(res.headers["cache-control"], "no-store");
  assert.equal(res.headers["x-content-type-options"], "nosniff");
  assert.equal(res.headers["access-control-allow-origin"], undefined);
  return res;
}

async function reject(body, code = 400, options) {
  const before = calls.length;
  const r = await request(body, options);
  assert.equal(r.code, code);
  assert.deepEqual(Object.keys(r.value), ["error"]);
  assert.equal(calls.length, before);
  return r;
}

test("posts only the seven normalized fields to the fixed service and returns only the two URLs", async () => {
  const full = {
    ...project, name: "é".repeat(16), symbol: "é".repeat(5), description: "b".repeat(500),
    website: "https://example.com/" + "p".repeat(180), twitter: "https://x.com/author", telegram: "https://t.me/launch",
  };
  assert.equal(full.website.length, 200);
  upstream = () => Response.json({ ...pin, other: "omit" });
  for (const form of [
    { ...full, description: " \n" + full.description + " ", name: "  " + full.name, symbol: full.symbol + " " },
    JSON.stringify(full), Buffer.from(JSON.stringify(full)), Object.assign(Object.create(null), full),
  ]) {
    const r = await request(form, {
      headers: { "content-type": "application/json; charset=UTF-8", authorization: "omit", cookie: "omit" },
    });
    assert.equal(r.code, 200);
    assert.deepEqual(r.value, pin);
    const [url, options] = calls.at(-1);
    assert.equal(url, AMM + "/metadata");
    assert.equal(options.method, "POST");
    assert.equal(options.redirect, "error");
    assert.ok(options.signal instanceof AbortSignal);
    assert.deepEqual(JSON.parse(options.body), full);
    assert.deepEqual(options.headers, { "content-type": "application/json", accept: "application/json" });
  }
  assert.equal(calls.length, 4);
});

test("accepts PNG, JPEG, GIF and WebP and checks the service's file extensions", async () => {
  for (const [type, fixture] of [["png", png], ["jpeg", jpeg], ["gif", gif], ["webp", webp], ["webp", lossless], ["webp", animated]]) {
    const image = data(type, fixture);
    const expected = stored(type === "jpeg" ? "jpg" : type);
    upstream = () => Response.json(expected);
    const r = await request({ ...project, image });
    assert.equal(r.code, 200, type);
    assert.deepEqual(r.value, expected);
    assert.deepEqual(JSON.parse(calls.at(-1)[1].body), { ...project, ...empty, image });
  }
});

test("requires an exact Launch host and origin and JSON POST", async () => {
  for (const method of ["GET", "OPTIONS", "PUT", "PATCH"]) {
    const r = await reject(project, 405, { method });
    assert.equal(r.headers.allow, "POST");
  }
  for (const headers of [
    { host: "other.example.org" }, { host: HOST + ".example.org" }, { origin: undefined }, { origin: "null" },
    { origin: "https://" + HOST + ".example.org" }, { origin: "http://" + HOST }, { "sec-fetch-site": "cross-site" },
  ]) await reject(project, 403, { headers });
  for (const headers of [
    { "content-type": undefined }, { "content-type": "text/plain" }, { "content-type": "application/jsonp" },
    { "content-type": "application/json;charset=utf-16" }, { "content-encoding": "gzip" },
  ]) await reject(project, 415, { headers });
  await reject(project, 400, { headers: { "content-length": "42x" } });
  await reject(project, 413, { headers: { "content-length": "1500001" } });
  await reject(" ".repeat(1_500_001), 413);
  await reject({ ...project, description: " ".repeat(1_500_000) }, 413);
});

test("rejects malformed JSON, unexpected properties, missing fields and invalid or overlong text", async () => {
  for (const bad of [
    "null", "[]", "{", Buffer.from([0xff]), true, 123, [], null, {},
    JSON.stringify(project).slice(0, -1) + ',"__proto__":{}}',
  ]) await reject(bad);
  for (const field of Object.keys({ ...project, ...empty })) {
    await reject({ ...project, [field]: null });
    await reject({ ...project, [field]: ["value"] });
  }
  for (const field of ["name", "symbol", "image"]) {
    const body = { ...project };
    delete body[field];
    await reject(body);
    await reject({ ...body, [field]: "  " });
  }
  for (const fields of [
    { uri: pin.uri }, { wallet: "extra" }, { constructor: "x" }, { name: "é".repeat(16) + "x" },
    { symbol: "é".repeat(5) + "x" }, { name: "one\nline" }, { name: "x\u0000" }, { symbol: "A B" },
    { symbol: 'a"b' }, { symbol: "x/y" }, { symbol: "y\\z" }, { description: "\ud800" },
    { name: "one\u202etwo" }, { description: "a".repeat(501) }, { description: "😀".repeat(251) },
  ]) await reject({ ...project, ...fields });
});

test("allows public HTTPS websites and the declared social domains only", async () => {
  for (const twitter of ["https://twitter.com/user", "https://www.x.com/user"]) {
    const r = await request({ ...project, twitter, website: " https://example.org/path?x=a%20b ", telegram: "https://www.t.me/group" });
    assert.equal(r.code, 200);
    assert.equal(JSON.parse(calls.at(-1)[1].body).website, "https://example.org/path?x=a%20b");
  }
  for (const website of [
    "http://example.org", "https://", "https:///example.org", "javascript:0", "https://example.org:99999",
    "https://example.org:8080", "https://example.org/?access_token=", "https://example.org/?api%2Dkey=",
    "https://example.org:", "https://example.org:0", "https://user:pass@example.org", "https://@example.org",
    "https://example.org\\@site.com", "https://example.org/a b", "https://example.org/%xx", "https://example.org/%0a",
    "https://a_.net", "https://a..net", "https://example.org/" + "p".repeat(181), "https://localhost",
    "https://a.localhost", "https://router.lan", "https://db.internal", "https://x.local", "https://localhost.",
    "https://127.0.0.1", "https://127.1", "https://0x7f000001", "https://%31%32%37.0.0.1", "https://[::1]",
  ]) await reject({ ...project, website });
  for (const fields of [
    { twitter: "https://x.com.example.org/user" }, { twitter: "https://twitter.com:5555/user" },
    { twitter: "https://x.com@evil.org" }, { twitter: "https://other.twitter.com/user" },
    { telegram: "https://example.org/t.me" }, { telegram: "https://t.me.example.org" },
  ]) await reject({ ...project, ...fields });
});

function edited(bytes, edit) {
  const b = Buffer.from(bytes, "base64");
  edit(b);
  return b.toString("base64");
}

test("enforces canonical data URLs, magic, framing and image bounds", async () => {
  for (const image of [
    data("svg+xml", png), data("jpg", jpeg), data("jpeg", png), data("png", gif), data("webp", png),
    data("gif", webp), data("png", png.slice(0, -1)), data("gif", gif + "="), data("png", png + "\n"),
    data("png", png.slice(0, -2) + "J="), data("png", edited(png, b => b[45] ^= 1)),
    data("png", edited(png, b => { b.writeUInt32BE(4097, 16); b.writeUInt32BE(crc32(b.subarray(12, 29)), 29); })),
    data("jpeg", edited(jpeg, b => b[b.length - 1] = 0)), data("jpeg", edited(jpeg, b => b[b.indexOf(Buffer.from([255, 192])) + 7] = 32)),
    data("gif", edited(gif, b => b[6] = 0)), data("gif", edited(gif, b => b[b.length - 1] = 0)),
    data("webp", edited(webp, b => b[4]++)), data("webp", edited(lossless, b => b[21] = b[22] = 255)),
    data("webp", edited(animated, b => b[b.indexOf("ANMF") + 8] = 1)),
    "https://example.org/image.png", project.image + " ", project.image.replace(";base64,", ";charset=UTF-8;base64,"),
  ]) await reject({ ...project, image });
});

test("accepts exactly 1 MB of PNG and rejects a single extra byte", async () => {
  const padded = n => {
    const original = Buffer.from(png, "base64");
    const extra = Buffer.alloc(n - original.length);
    extra.writeUInt32BE(extra.length - 12);
    extra.write("teSt", 4);
    extra.writeUInt32BE(crc32(extra.subarray(4, -4)), extra.length - 4);
    const body = Buffer.concat([original.subarray(0, -12), extra, original.subarray(-12)]);
    return { ...project, image: data("png", body.toString("base64")) };
  };
  assert.equal((await request(padded(1_000_000))).code, 200);
  await reject(padded(1_000_001), 413);
});

async function failure(mock) {
  upstream = mock;
  const r = await request();
  assert.equal(r.code, 502);
  assert.deepEqual(r.value, { error: "Could not store the project." });
}

test("checks both CIDs or a matching pair on the one AMM origin", async () => {
  for (const value of [
    null, {}, { uri: pin.uri }, { ...pin, image: [] }, { ...pin, uri: pin.uri.slice(0, -1) },
    { ...pin, uri: pin.uri.replace("Qm", "Q0") }, { ...pin, uri: IPFS + "Qm" + "O".repeat(44) },
    { ...pin, image: IPFS + "baf" + "9".repeat(56) }, { ...pin, image: pin.image + "?a" },
    { ...pin, image: pin.image.replace("cloud", "cloud.example.org") }, { ...pin, image: pin.image + "/other" },
    { ...pin, image: stored("png").image }, stored("jpg"), { ...stored("png"), image: AMM + "/m/abcdef0123456788.png" },
    { ...stored("png"), uri: root + ".json#more" }, { ...stored("png"), uri: root.replace("abcdef", "ABCDEF") + ".json" },
    { ...stored("png"), image: stored("png").image.replace("https:", "http:") },
  ]) await failure(() => Response.json(value));
});

test("hides upstream failure details and refuses redirects and oversized responses", async () => {
  for (const mock of [
    () => { throw new Error("opaque"); }, () => Response.json({ reason: "opaque" }, { status: 429 }),
    () => Response.redirect("https://example.org"), () => new Response(JSON.stringify(pin)),
    () => Response.json({ ...pin, other: "x".repeat(2048) }),
    () => new Response("{", { headers: { "content-type": "application/json" } }),
    () => Object.defineProperty(Response.json(pin), "url", { value: AMM + "/other" }),
    () => Object.defineProperty(Response.json(pin), "redirected", { value: true }),
  ]) await failure(mock);
});

test("limits unsuccessful submissions too and expires the per-address budget after ten minutes", async t => {
  let now = Date.now();
  t.mock.method(Date, "now", () => now);
  const ip = "203.0.113.100";
  for (let i = 0; i < 10; i++) await reject({}, 400, { ip, headers: { "x-forwarded-for": "203.0.113." + i } });
  const blocked = await reject(project, 429, { ip });
  assert.equal(blocked.headers["retry-after"], "600");
  assert.equal((await request()).code, 200);
  now += 599_999;
  await reject(project, 429, { ip });
  now++;
  assert.equal((await request(project, { ip })).code, 200);
});

test("simultaneous uploads share an IPv6 /64 budget and release their slots on failures", async () => {
  let release;
  const gate = new Promise(resolve => { release = resolve; });
  upstream = async () => { await gate; throw new Error("opaque"); };
  const a = request(project, { ip: "2001:db8::1" });
  const b = request(project, { ip: "2001:0db8:0000:0000:aa:bb:cc:dd" });
  try {
    assert.equal(calls.length, 2);
    await reject(project, 429, { ip: "2001:db8::f" });
  } finally {
    release();
  }
  assert.deepEqual((await Promise.all([a, b])).map(r => r.code), [502, 502]);
  upstream = () => Response.json(pin);
  assert.equal((await request(project, { ip: "2001:db8::f" })).code, 200);
});

test("bounds concurrent work across clients and recovers after successful uploads", async () => {
  let release;
  const gate = new Promise(resolve => { release = resolve; });
  upstream = async () => { await gate; return Response.json(pin); };
  const pending = Array.from({ length: 16 }, () => request());
  try {
    assert.equal(calls.length, 16);
    await reject(project, 503);
  } finally {
    release();
  }
  assert.ok((await Promise.all(pending)).every(r => r.code === 200));
  assert.equal((await request()).code, 200);
});
