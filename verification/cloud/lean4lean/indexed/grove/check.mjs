// Finite syntax experiment only. Run with node grove/check.mjs from indexed.
// No proof files, checker code, certificates or VM logs are read.
import assert from 'node:assert/strict';

const maxSize = 34, normal = 100_000, eager = 1_000_000;

// A number denotes a Church numeral, an array denotes an application.
// Generate syntax by literal node count including the numeral's two
// lambdas. The final application to I contributes three further nodes.
function* bodies(limit) {
  const blocks = Array.from({length: limit + 1}, () => []);
  const inputs = Array.from({length: limit + 1}, () => []);
  inputs[1].push('f');
  for (let n = 1; n + 3 <= limit; n++) {
    if (n >= 3 && n % 2 === 1) blocks[n].push((n - 3) / 2);
    for (let left = 1; left < n - 1; left++) {
      const right = n - left - 1;
      for (const q of blocks[left]) {
        for (const r of blocks[right]) blocks[n].push([q, r]);
        for (const y of inputs[right]) inputs[n].push([q, y]);
      }
    }
    for (const x of inputs[n]) yield {x, size: n + 3};
  }
}

// Evaluate by spine rewriting, with no use of the cost formulas.
// Each literal numeral consumes two operands in one local beta batch.
// D x y = y costs one batch if inlined. Named D starts a new round.
// The extra two rounds account for the opening of C and the final I.
function execute(tree) {
  const pending = ['I'];
  let head = tree, here = 0, peak = 0, first = null, rounds = 2, inline = 2;
  for (;;) {
    while (Array.isArray(head)) {
      pending.push(head[1]);
      head = head[0];
    }
    if (head === 'I') {
      assert.equal(pending.length, 0);
      return {done: true, rounds, inline, first, depth: Math.max(peak, here + 2)};
    }
    inline++;
    if (head === 'f') {
      assert.equal(pending.length, 1);
      first ??= here + 3;
      peak = Math.max(peak, here + 3);
      if (++rounds > eager) return {done: false, rounds, first, peak};
      here = 0;
      head = pending.pop();
    } else {
      assert(Number.isInteger(head) && pending.length >= 2);
      const op = pending.pop();
      let y = pending.pop();
      for (let i = 0; i < head; i++) y = [op, y];
      head = y;
      here++;
    }
  }
}

// First prediction, via arithmetic on trees. Clip products and powers
// at one million. In particular a saturated operand can still disappear
// through multiplication by zero, exponent zero, or a base of zero or one.
function times(a, b) {
  return Math.min(eager, a * b); // a*b <= 10^12, an exact JS integer
}
function power(base, exponent) {
  let product = 1;
  while (exponent) {
    if (exponent % 2) product = times(product, base);
    exponent = Math.floor(exponent / 2);
    base = times(base, base);
  }
  return product;
}
function value(q) {
  return Array.isArray(q) ? power(value(q[1]), value(q[0])) : q;
}
function uses(x) {
  return x === 'f' ? 1 : times(value(x[0]), uses(x[1]));
}
assert.deepEqual([power(0, 0), power(eager, 0), power(0, eager),
  power(1, eager), times(eager, 0)], [1, 1, 0, 1, 0]);

// Second prediction, via higher-order endomorphisms. Each numeral
// at a higher order iterates a transformer. A ground operation acts
// on a record of exact BigInt costs. This interpreter visits no D calls.
function tick(level, t) {
  if (level) return arg => tick(level - 1, t(arg));
  return {...t, h: t.h + 1n, naive: t.naive + 1n, overhead: t.overhead + 1n};
}
function meaning(q, level) {
  if (Array.isArray(q)) return meaning(q[0], level + 1)(meaning(q[1], level));
  if (level) return op => arg => {
    for (let i = 0; i < q; i++) arg = op(arg);
    return tick(level - 1, arg);
  };
  const r = BigInt(q);
  return t => ({
    calls: r * t.calls,
    h: 1n + (r === 0n || t.calls === 0n ? r * t.h : t.h),
    naive: 1n + t.naive,
    overhead: 1n + r * t.overhead
  });
}
function measure(x) {
  if (x === 'f') return {calls: 1n, h: 0n, naive: 0n, overhead: 0n};
  return meaning(x[0], 0)(measure(x[1]));
}
function least(x) {
  if (x === 'f') return Infinity;
  return Array.isArray(x) ? Math.min(least(x[0]), least(x[1])) : x;
}

const seen = new Set(), winners = [], overflow = [];
let complete = 0, positive = 0, strict = 0, silent = 0, over = 0, under = 0;
let firstOver, firstUnder, largestUnder;
let activeWithZero = 0;
for (const {x, size} of bodies(maxSize)) {
  const key = JSON.stringify(x);
  assert(!seen.has(key));
  seen.add(key);
  const minimum = least(x);
  if (minimum >= 1) positive++;
  if (minimum >= 2) strict++;
  const got = execute(x);
  const {calls, h, naive, overhead} = measure(x);
  const depth = h + (calls === 0n ? 2n : 3n);
  const inline = 2n + overhead + calls;
  const savings = inline - depth;
  const clipped = Math.min(eager + 1, uses(x) + 2);
  assert.equal(got.rounds, clipped, key);
  assert.equal(got.done, calls + 2n <= BigInt(eager), key);
  if (calls === 0n) {
    silent++;
    assert.equal(got.first, null, key);
    assert.equal(savings, 0n, key);
  } else {
    assert.equal(BigInt(got.first), depth, key);
    // Test a strengthening beyond positive-only trees. Even with
    // zero in the syntax, reaching f may force the direct formula.
    if (minimum === 0) activeWithZero++;
    assert.equal(naive + 3n, depth, key);
    assert(calls - 1n <= savings && savings <= (calls - 1n) * (depth - 3n), key);
  }
  assert.equal(savings === 0n, calls <= 1n, key);
  if (!got.done) {
    assert.equal(got.peak, got.first, key);
    overflow.push(x);
    continue; // no claim of observed termination or full inline cost
  }
  complete++;
  assert.equal(BigInt(got.rounds), calls + 2n, key);
  assert.equal(BigInt(got.depth), depth, key);
  assert.equal(BigInt(got.inline), inline, key);
  if (got.rounds > normal) winners.push({x, size, ...got});
  if (minimum >= 1) assert.equal(naive + 3n, depth, key);
  if (naive + 3n !== depth) {
    const example = {x, size, measured: got.depth, naive: Number(naive + 3n)};
    if (naive + 3n > depth) { over++; firstOver ??= example; }
    else {
      under++;
      firstUnder ??= example;
      if (!largestUnder || example.measured - example.naive > largestUnder.measured - largestUnder.naive)
        largestUnder = example;
    }
  }
}

const triple = (a, b, c) => [[[a, b], c], 'f'];
assert.deepEqual([seen.size, positive, strict, complete], [30995, 1076, 185, 30987]);
assert.deepEqual(winners.map(w => [w.x, w.size, w.rounds, w.depth]),
  [[triple(2, 3, 4), 34, 262146, 17]]);
assert.deepEqual(overflow, [
  triple(3, 3, 2), triple(2, 4, 3), triple(3, 3, 3), triple(4, 2, 3),
  triple(2, 5, 2), triple(3, 4, 2), triple(4, 3, 2), triple(5, 2, 2)
]);
assert.deepEqual(firstOver, {x: [0, 'f'], size: 8, measured: 3, naive: 4});
assert.deepEqual(firstUnder, {x: [3, [0, 'f']], size: 18, measured: 6, naive: 5});
console.log(JSON.stringify({total: seen.size, positive, strict, complete, silent, winners, overflow}));
console.log(JSON.stringify({activeWithZero, over, under, firstOver, firstUnder, largestUnder}));
console.log('Finite JS experiment. Overflow runs stop after the eager round limit.');
