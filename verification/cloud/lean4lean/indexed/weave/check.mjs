// Independent syntax experiment. No Rocq objects, checker implementation,
// parser, proof logs or precomputed costs are consumed here.
import assert from 'node:assert/strict';

const lam = make => {
  const variable = Symbol();
  return {variable, body: make(variable)};
};
const app = (op, arg) => ({op, arg});
const put = (e, slots) => {
  if (typeof e !== 'object') return slots.get(e) ?? e;
  if ('variable' in e) {
    const body = put(e.body, slots);
    return body === e.body ? e : {variable: e.variable, body};
  }
  const op = put(e.op, slots), arg = put(e.arg, slots);
  return op === e.op && arg === e.arg ? e : app(op, arg);
};

// All arguments at a head redex are closed. Distinct binder symbols
// avoid capture. Collect the literal lambda prefix before substituting.
// Count local work until a delta step or a terminal lambda. A limit
// bounds the experiment even on a loop or an enormous expansion.
function evaluate(e, defs = {}, limit = 3_200_000) {
  const stack = [];
  let rounds = 1, depth = 0, beta = 0, first = null;
  for (let i = 0; i < limit; ++i) {
    while (typeof e === 'object' && 'op' in e) {
      stack.push(e.arg);
      e = e.op;
    }
    if (typeof e === 'string') {
      assert(Object.hasOwn(defs, e) && stack.length > 0);
      depth = Math.max(depth, beta + 2);
      if (e === 'D') first ??= depth;
      rounds++;
      beta = 0;
      e = defs[e];
    } else {
      assert(typeof e === 'object' && 'variable' in e);
      if (stack.length === 0)
        return {head: e, rounds, depth: Math.max(depth, beta + 1), first};
      const slots = new Map();
      while (stack.length && typeof e === 'object' && 'variable' in e) {
        slots.set(e.variable, stack.pop());
        e = e.body;
      }
      e = put(e, slots);
      beta++;
    }
  }
  return {stopped: true, rounds, depth, first};
}

const I = lam(x => x), J = lam(x => app(I, x));
const keep = lam(x => lam(_ => x)), drop = lam(_ => lam(_ => I));
const pass = lam(_ => lam(x => x)), twice = lam(f => lam(x => app(f, app(f, x))));
const self = lam(x => app(x, x)), omega = app(self, self);
const test = lam(f => app(f, I));
const delay = lam(f => app(app(lam(_ => f), I), I));
const query = p => app('C', app('D', p));
let comparisons = 0;
function check(e, defs, head, rounds, depth) {
  const got = evaluate(e, defs);
  assert.equal(got.head, head);
  assert.equal(got.rounds, rounds);
  assert.equal(got.depth, depth);
  comparisons++;
}

for (const [C, depth] of [[test, 3], [delay, 4]]) {
  for (const p of [I, J]) {
    check(query(p), {C, D: keep}, p, 3, depth);
    check(query(p), {C, D: drop}, I, 3, depth);
  }
  check(query(omega), {C, D: drop}, I, 3, depth);
  assert(evaluate(query(omega), {C, D: keep}, 200).stopped);
}
// Replacing the still-pending application by a literal lambda merges
// beta work, falsifying an unrestricted additive price law.
check(app(delay, lam(x => x)), {}, I, 1, 3);

// Empty and multiple argument lists, with operators projected by
// position. Reversing all operands or flattening in source order fails.
function select(index, arity, args = []) {
  return args.length === arity ? args[index]
    : lam(x => select(index, arity, [...args, x]));
}
for (let rows = 1; rows <= 9; rows++) {
  const byCall = Array.from({length: rows}, (_, i) =>
    Array.from({length: (rows + i) % 4}, (_, j) => (i + j) % 2 ? I : J));
  const pending = [J, ...byCall.flat()];
  for (let j = 0; j < pending.length; j++) {
    const defs = {D: select(j, pending.length)};
    let e = app('D', J);
    byCall.forEach((args, i) => {
      const name = 'frame' + i;
      defs[name] = lam(f => args.reduce(app, f));
      e = app(name, e);
    });
    check(e, defs, pending[j], rows + 2, 3);
  }
}

const iterate = (n, op, x) => {
  for (let i = 0; i < n; i++) x = app(op, x);
  return x;
};
for (let uses = 1; uses <= 64; ++uses) {
  const C = lam(f => iterate(uses, f, I));
  check(query(J), {C, D: pass}, I, uses + 2, 3);
  check(query(J), {C, D: keep}, J, 3, 3);
  check(app(C, app(pass, J)), {}, I, 1, uses + 2);
}

const caps = [100000, 1000000], last = [-1, -1];
for (let n = 0; n <= 20; ++n) {
  const C = lam(f => app(iterate(n, twice, f), I));
  const named = evaluate(query(I), {C, D: pass});
  assert.equal(named.head, I);
  assert.equal(named.rounds, 2 ** n + 2);
  assert.equal(named.depth, n + 3);
  assert.equal(named.first, named.depth);
  caps.forEach((cap, i) => { if (named.rounds <= cap) last[i] = n; });
  check(app(C, app(pass, I)), {}, I, 1, 2 ** (n + 1) + 1);
  if (n === 17) console.log('n = 17, measured named rounds/depth', named.rounds, named.depth);
}
assert.deepEqual(last, [16, 19]);
console.log('Finite comparisons', comparisons, 'last doubling indices', ...last);

// A higher-order candidate for the next theorem. Each level squares
// the transformer. The cap prevents inferring termination from a prefix.
for (let n = 0; n <= 5; ++n) {
  const higher = lam(h => lam(f => app(h, app(h, f))));
  const C = lam(f => app(app(iterate(n, higher, twice), f), I));
  const seen = evaluate(query(I), {C, D: pass}, 300000);
  assert.equal(Boolean(seen.stopped), n === 5);
  assert.equal(seen.depth, 2 ** (n + 1) + 2);
  if (!seen.stopped) {
    assert.equal(seen.head, I);
    assert.equal(seen.rounds, 2 ** (2 ** n) + 2);
    console.log('higher', n, 'completed rounds/depth', seen.rounds, seen.depth);
  } else {
    console.log('higher', n, 'incomplete prefix rounds/peak', seen.rounds, seen.depth);
  }
}
// Smaller candidates use Church numerals at successively lower types.
// In the syntax (two three four) f the head count should be 4^(3^2).
const numeral = n => lam(f => lam(x => iterate(n, f, x)));
const nodes = e => typeof e !== 'object' ? 1 :
  ('variable' in e ? 1 + nodes(e.body) : 1 + nodes(e.op) + nodes(e.arg));
for (const [a, b, c] of [[2,3,3], [2,4,2], [2,3,4], [3,2,5]]) {
  const series = app(app(numeral(a), numeral(b)), numeral(c));
  const C = lam(f => app(app(series, f), I));
  const seen = evaluate(query(I), {C, D: pass});
  assert.equal(seen.head, I);
  assert.equal(seen.rounds, c ** (b ** a) + 2);
  const initial = Array.from({length: a + 1}, (_, j) => b ** j)
    .reduce((sum, count) => sum + count, 0);
  assert.equal(seen.depth, 4 + initial);
  console.log('Church', a, b, c, 'nodes/rounds/depth', nodes(C.body), seen.rounds, seen.depth);
}
// Rank just this three-numeral grammar. BigInt guards the cap
// comparison. The base is at least two, so exponents over 19 fail.
const choices = [];
for (let a = 2; a <= 19; a++)
  for (let b = 2; b <= 19; b++) {
    const exponent = BigInt(b) ** BigInt(a);
    if (exponent > 19n) continue;
    for (let c = 2; ; c++) {
      const rounds = BigInt(c) ** exponent + 2n;
      if (rounds > BigInt(caps[1])) break;
      if (rounds <= BigInt(caps[0])) continue;
      const series = app(app(numeral(a), numeral(b)), numeral(c));
      const C = lam(f => app(app(series, f), I));
      choices.push({a,b,c,nodes: nodes(C.body),rounds: Number(rounds)});
    }
  }
choices.sort((u, v) => u.nodes - v.nodes);
assert.equal(choices[0].nodes, 34);
assert.equal(choices.filter(item => item.nodes === 34).length, 1);
console.log('Formula search, triple candidates', choices.length, 'smallest', choices[0]);
console.log('JavaScript experiment only. No proof or declaration checking.');
