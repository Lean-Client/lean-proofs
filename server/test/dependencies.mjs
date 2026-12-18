import { test } from "node:test";
import assert from "node:assert/strict";
import { TOKEN, TOKEN_2022, ATA } from "../../web/src/market.js";
import { createDirectory } from "../programs.mjs";

function row(names, frozen = "upgradeable") {
  const cluster = "devnet", d = createDirectory({ cluster, rpcs: {}, records: () => [], bounties: () => [] });
  for (const address of ["caller", ...names]) {
    d.apply({ t: "prog", p: { cluster, address } });
    const f = address === "caller" ? { frozen: "frozen", scan: { names } } : { frozen, authority: "fixture" };
    d.apply({ t: "pfact", key: cluster + ":" + address, f });
  }
  return d.get("caller").program;
}

test("exact core token IDs retain status and authority without the general warning", () => {
  const p = row([TOKEN, TOKEN_2022, ATA]);
  assert.deepEqual(p.warnings, []);
  assert.equal(p.depends.calls.length, 3);
  assert(p.depends.calls.every(c => c.core_token && c.known_as && c.frozen === "upgradeable" && c.authority === "fixture"));
});

test("other upgradeable dependencies and unreadable token programs keep their warnings", () => {
  for (const address of ["unrelated", "MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr"])
    assert.deepEqual(row([TOKEN_2022, address]).warnings, ["names_upgradeable_program"]);
  assert.deepEqual(row([TOKEN_2022], "unknown").warnings, ["names_program_of_unknown_state"]);
});
