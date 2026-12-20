import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { test } from "node:test";
import { gunzipSync } from "node:zlib";
import { DEV_FREE } from "../src/devnet.js";
import { b58encode } from "../src/market.js";
import { checkArchive, checkPackage, readTar } from "../src/pkg.js";
import { proofExamples } from "../src/proofExamples.js";
import { makePackage, makeSolution } from "../src/sponsor.js";

// Only our reviewed examples. Before changing a digest, replay Bounty.lean
// and Solution.lean with Lean 4.36.0, both preflight probes and both kernels.
// The normal web tests never run submitted source or require Lean.
const checked = {
  quota: "bb58c765108d0fcdb0b527a5ff2d016568d7473e94af7e265e634057805ab42c",
  vault: "69d4bee62370eb8d0efa19777772c12c1800f356828a10758483c2d36ecff5aa"
};
const program = b58encode(new Uint8Array(32).fill(7));
const unpack = async blob => readTar(gunzipSync(await blob.arrayBuffer()));
const text = f => new TextDecoder().decode(f.data);

test("the proof picker contains exactly the reviewed pairs", () => {
  assert.deepEqual(proofExamples.map(t => t.id).sort(), Object.keys(checked).sort());
});

for (const { id, label, title, description, statement, solution } of proofExamples) {
  test(`${label} round-trips through the publication format on both networks`, async () => {
    assert.equal(createHash("sha256").update(statement + "\0" + solution).digest("hex"), checked[id]);
    assert.match(description, /https:\/\/github\.com\/Lean-Client\/lean-rattle\/blob\/[a-f0-9]{40}\//);
    const files = await unpack(await makeSolution(solution));
    assert.deepEqual(checkArchive(files), [{path:"Solution.lean",size:Buffer.byteLength(solution)}]);
    assert.equal(text(files[0]), solution);
    for (const release of [null, DEV_FREE]) {
      const pkg = await checkPackage(await unpack(await makePackage(program,title,description,statement,release)));
      assert.equal(pkg.meta.cluster, release?.cluster ?? "mainnet-beta");
      assert.equal(pkg.meta.program, program);
      assert.equal(pkg.buildHash, null);
      assert.equal(text(pkg.files.find(f => f.path === "Bounty.lean")), statement);
      assert.equal(text(pkg.files.find(f => f.path === "README.md")), `# ${title}\n\n${description}\n`);
    }
  });
}
