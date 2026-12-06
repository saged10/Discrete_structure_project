const fs = require('fs');
const vm = require('vm');
const assert = require('assert');

const source = fs.readFileSync(__dirname + '/script.js', 'utf8');
const pure = source.slice(0, source.indexOf('/* ---------- Keypad ---------- */')) +
  '\nthis.api = { parse, ev, varsOf, rows, prove, str };';
const context = {};
vm.createContext(context);
vm.runInContext(pure, context);
const { parse, ev, varsOf, rows, prove, str } = context.api;

let passed = 0;
function test(name, fn) {
  fn();
  passed += 1;
  console.log('ok - ' + name);
}
function equivalent(left, right, n = 4) {
  const a = parse(left, n);
  const b = parse(right, n);
  const vs = [...new Set([...varsOf(a), ...varsOf(b)])].sort();
  return rows(vs).every(env => ev(a, env) === ev(b, env));
}
function mustBeEquivalent(left, right, n) {
  assert.strictEqual(equivalent(left, right, n), true, `${left} should equal ${right}`);
  assert.ok(prove(parse(left, n), parse(right, n)), `No proof for ${left} ≡ ${right}`);
}
function mustNotBeEquivalent(left, right, n) {
  assert.strictEqual(equivalent(left, right, n), false, `${left} should not equal ${right}`);
  assert.strictEqual(prove(parse(left, n), parse(right, n)), null, `False proof for ${left} ≢ ${right}`);
}

test('parser precedence and canonical formatting', () => {
  assert.strictEqual(str(parse('p ∧ q ∨ r', 3)), '(p ∧ q) ∨ r');
  assert.strictEqual(str(parse('p → q → r', 3)), 'p → (q → r)');
  assert.strictEqual(str(parse('¬(p ∨ q)', 3)), '¬(p ∨ q)');
});
test('constants and identity laws', () => {
  mustBeEquivalent('p ∨ F', 'p', 1);
  mustBeEquivalent('p ∧ T', 'p', 1);
  mustBeEquivalent('¬T', 'F', 1);
});
test('De Morgan, implication, biconditional and XOR', () => {
  mustBeEquivalent('¬(p ∧ q)', '¬p ∨ ¬q', 2);
  mustBeEquivalent('¬(p ∨ q)', '¬p ∧ ¬q', 2);
  mustBeEquivalent('p → q', '¬q → ¬p', 2);
  mustBeEquivalent('p → q', '¬p ∨ q', 2);
  mustBeEquivalent('p ↔ q', '(p → q) ∧ (q → p)', 2);
  mustBeEquivalent('p ⊕ q', '(p ∨ q) ∧ ¬(p ∧ q)', 2);
});
test('distribution, absorption and complex negations', () => {
  mustBeEquivalent('p ∧ (q ∨ r)', '(p ∧ q) ∨ (p ∧ r)', 3);
  mustBeEquivalent('p ∨ (p ∧ q)', 'p', 2);
  mustBeEquivalent('¬(p → q)', 'p ∧ ¬q', 2);
  mustBeEquivalent('¬(p ↔ q)', 'p ⊕ q', 2);
  mustBeEquivalent('¬(p ⊕ q)', 'p ↔ q', 2);
});
test('non-equivalence is never proved', () => {
  mustNotBeEquivalent('p → q', 'q → p', 2);
  mustNotBeEquivalent('p ∧ q', 'p ∨ q', 2);
});
test('operator aliases and invalid input', () => {
  mustBeEquivalent('~p', '¬p', 1);
  mustBeEquivalent('p & q', 'p ∧ q', 2);
  mustBeEquivalent('p | q', 'p ∨ q', 2);
  mustBeEquivalent('p xor q', 'p ⊕ q', 2);
  mustBeEquivalent('p -> q', 'p → q', 2);
  mustBeEquivalent('p <-> q', 'p ↔ q', 2);
  for (const expression of ['', 'p q', 'p&&', '(p', 'p)', 'x', 'r']) {
    assert.throws(() => parse(expression, expression === 'r' ? 2 : 3));
  }
});
test('deterministic fuzz: no unsound proof', () => {
  let seed = 0x9e3779b9;
  const random = () => ((seed = (seed * 1664525 + 1013904223) >>> 0) / 0x100000000);
  const atoms = ['p', 'q', 'r', 'T', 'F'];
  const ops = ['∧', '∨', '⊕', '→', '↔'];
  function generate(depth) {
    if (depth <= 0 || random() < .3) return atoms[Math.floor(random() * atoms.length)];
    if (random() < .25) return '¬(' + generate(depth - 1) + ')';
    return '(' + generate(depth - 1) + ops[Math.floor(random() * ops.length)] + generate(depth - 1) + ')';
  }
  for (let i = 0; i < 2000; i += 1) {
    const left = generate(4), right = generate(4);
    const a = parse(left, 3), b = parse(right, 3);
    const vs = [...new Set([...varsOf(a), ...varsOf(b)])].sort();
    const isEquivalent = rows(vs).every(env => ev(a, env) === ev(b, env));
    const proof = prove(a, b);
    assert.ok(!proof || isEquivalent, `Unsound proof for ${left} and ${right}`);
  }
});

console.log(`\n${passed} engine test groups passed`);
