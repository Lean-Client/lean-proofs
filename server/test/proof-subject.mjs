// No chain or compiler. All four statements attach the same synthetic bytes.
import assert from "node:assert/strict";
import { test } from "node:test";
import { createDirectory } from "../programs.mjs";
import { digest } from "../programdata.mjs";
import { proofSubject } from "../../web/src/proofSubject.js";

const cluster = "devnet", address = "fixture", bytes = Buffer.from("bytes");
const code = digest(bytes), buildHash = code.sha256;
const standard = { id: "s", slots: { P1: { title: "Example" } } };
const base = { kind: "preflight", result: "ok", flags: [], build_hash: buildHash };
const slot = { standard: "s", slot: "P1" };
for (const [subject, tags] of [
  ["custom", {}], ["source", { ...slot, level: "source" }],
  ["model", { ...slot, level: "model" }], ["bytecode", { ...slot, level: "bytecode" }],
]) test("same build, " + subject + " statement", () => {
  const pf = { ...base, ...tags, statement_hash: "statement" };
  const st = { buildHash, files: [{ path: "program.so", sha256: buildHash }], preflight: "pf" };
  const dir = createDirectory({
    cluster, standard, rpcs: {}, fileBytes: h => h === buildHash ? bytes : null,
    statements: new Map([["statement", st]]),
    bounties: () => [{ address: "vault", program_id: address, statement_hash: "statement" }],
    records: () => [{ kind: "check", result: "accepted", bounty: "vault", statement_hash: "statement", hash: "rec" }],
    recordBy: new Map([["pf", { hash: "pf", text: JSON.stringify(pf) }]]),
  });
  dir.apply({ t: "prog", p: { cluster, address } });
  dir.apply({ t: "pfact", key: cluster + ":" + address, f: { program: true, frozen: "frozen", code } });
  const { program: row } = dir.get(address);
  const [prop] = row.properties;
  assert.equal(proofSubject(pf, buildHash), subject);
  assert.equal(prop.subject, subject);
  assert.equal(prop.build_hash, buildHash);
  assert.equal(prop.build, "match");
  assert.equal(row.build_match, "match");
  assert.equal(row.counts[subject], 1);
  assert.equal(row.counts.bytecode, Number(subject === "bytecode"));
  assert.equal(prop.slot, tags.slot ?? null);
  if (subject === "custom") assert.equal(row.slots.P1, null);
});

test("a missing or inconsistent standard binding cannot establish bytecode coverage", () => {
  const pf = { ...base, ...slot, level: "bytecode" };
  for (const patch of [{ slot: null }, { standard: "other" }, { slot: "P2" }, { level: null },
    { build_hash: "wrong" }, { kind: "check" }, { result: "refused" }])
    assert.equal(proofSubject({ ...pf, ...patch }, buildHash, standard), "custom");
  assert.equal(proofSubject({ ...pf, flags: ["MODEL_LEVEL"] }, buildHash, standard), "model");
  assert.equal(proofSubject(pf, null, standard), "custom");
});
