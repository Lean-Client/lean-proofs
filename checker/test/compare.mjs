// Offline regression test. Only our own tiny fixture is compiled. Mutations
// are data for Compare, never passed to a compiler or a kernel.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { execFileSync, spawnSync } from 'node:child_process';
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { delimiter, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const repo = fileURLToPath(new URL('../../', import.meta.url));
const root = execFileSync('lean', ['--print-prefix'], { cwd: repo, encoding: 'utf8' }).trim();
const bin = join(root, 'bin');

test('Compare binds both exports to the running Lean installation', () => {
  const cwd = mkdtempSync(join(tmpdir(), 'compare-'));
  const env = { ...process.env, LEAN_PATH: cwd, LEAN_SYSROOT: root, PATH: bin + delimiter + process.env.PATH };
  const opts = { cwd, env, encoding: 'utf8', timeout: 60000 };
  const lean = join(bin, 'lean');
  const compare = (...files) => {
    const r = spawnSync(lean, ['--run', join(repo, 'checker/Compare.lean'), ...files], opts);
    assert.ifError(r.error);
    return { status: r.status, text: (r.stderr + r.stdout).trim() };
  };
  try {
    writeFileSync(join(cwd, 'Fixture.lean'), [
      'import Init',
      'def Bounty.Target : Prop := True',
      'theorem Solution.target : Bounty.Target := True.intro',
    ].join('\n'));
    execFileSync(lean, ['Fixture.lean', '-o', 'Fixture.olean'], opts);
    const dump = (...names) => execFileSync(join(bin, 'leanexport'), ['Fixture', '--', 'Bounty.Target', ...names], opts);
    const axioms = ['propext', 'Classical.choice', 'Quot.sound'];
    const statement = dump();
    const solution = dump('Solution.target', ...axioms, 'List.map', 'Nat.add_comm');
    writeFileSync(join(cwd, 'xs'), statement);
    writeFileSync(join(cwd, 'sol'), solution);
    const accepted = { status: 0, text: 'compare: accept' };
    assert.deepEqual(compare('xs'), accepted);
    assert.deepEqual(compare('xs', 'sol'), accepted);

    const lines = solution.trim().split('\n').map(s => JSON.parse(s));
    const names = new Map([[0, '']]);
    for (const row of lines) if (row.str)
      names.set(row.in, [names.get(row.str.pre), row.str.str].filter(Boolean).join('.'));
    function mismatch(decl, name, ...files) {
      assert.ok(decl, name);
      const saved = decl.type;
      decl.type = lines.find(row => row.sort === 0).ie;
      writeFileSync(join(cwd, 'modified'), lines.map(r => JSON.stringify(r)).join('\n') + '\n');
      decl.type = saved;
      assert.deepEqual(compare(...files, 'modified'), {
        status: 1, text: 'compare: reject: declaration differs from Init: ' + name,
      });
    }
    for (const name of axioms)
      mismatch(lines.find(r => r.axiom && names.get(r.axiom.name) === name)?.axiom, name, 'xs');
    const deps = lines.flatMap(r => r.inductive?.types ?? []);
    mismatch(deps.find(d => names.get(d.name) === 'Iff'), 'Iff', 'xs');
    mismatch(deps.find(d => names.get(d.name) === 'Nonempty'), 'Nonempty');
  } finally { rmSync(cwd, { recursive: true, force: true }); }
});
