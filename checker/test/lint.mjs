import { test } from 'node:test';
import assert from 'node:assert/strict';
import { lint } from '../common.mjs';

test('quoted name components face the same lint rules', () => {
  for (const word of ['ofReduceBool', 'trustCompiler', 'sorry', 'admit', 'unsafe', 'native_decide']) {
    assert.deepEqual(lint('def x := Lean.«' + word + '»'), ['line 1: ' + word]);
  }
  assert.deepEqual(lint('def «a--b» := «ok/name»\ndef «a/-b» := "sorry"'), []);
  assert.deepEqual(lint('def «a--b» := sorry'), ['line 1: sorry']);
  assert.deepEqual(lint('def «a"b» := sorry'), ['line 1: sorry']);
  assert.ok(lint('set_option «pp.all» true').length);
  assert.deepEqual(lint('set_option maxHeartbeats 1000'), []);
  assert.ok(lint('def «unfinished := 2').length);
});

test('Lean raw strings preserve line numbers and end at the matching delimiter', () => {
  for (const literal of ['r"abc\\"', 'r#"one " -- sorry"#', 'r##"a "# /- " «admit» /-\nsorry"##']) {
    const src = 'def s := ' + literal + '\n';
    assert.deepEqual(lint(src), []);
    assert.deepEqual(lint(src + 'def x := sorry'), ['line ' + src.split('\n').length + ': sorry']);
  }
  assert.deepEqual(lint('/- r##" /- nested -/ « -/\n-- r###"\nexample := "«sorry»"'), []);
  assert.deepEqual(lint('def bar := "sorry"'), []);
  assert.ok(lint('def s := r##"no closing delimiter"#').length);
});
