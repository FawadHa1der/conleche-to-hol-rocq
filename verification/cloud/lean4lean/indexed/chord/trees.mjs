// Exploratory search outside the proved triple grammar. Enumerate trees
// before applying any numerical filter. Atomic numerals expand as N u y
// -> u^N y with remaining arguments intact. A visit to f consumes one
// named expansion. No declaration checks or proof objects are used.
import assert from 'node:assert/strict';
const limit = 34, maximum = 1000000;
const operators = Array.from({length: limit + 1}, () => []);
const inputs = Array.from({length: limit + 1}, () => []);
inputs[1].push('f');
for (let size = 1; size <= limit; ++size) {
  if (size >= 7 && size % 2) operators[size].push((size - 3) / 2);
  for (let l = 1; l < size - 1; ++l) {
    const r = size - l - 1;
    for (const left of operators[l]) {
      for (const right of operators[r]) operators[size].push([left, right]);
      for (const right of inputs[r]) inputs[size].push([left, right]);
    }
  }
}

function run(tree) {
  const stack = ['I'];
  let head = tree, depth = 0, first = null, calls = 0, peak = 0;
  for (;;) {
    while (Array.isArray(head)) {
      stack.push(head[1]);
      head = head[0];
    }
    if (head === 'I') {
      assert.equal(stack.length, 0);
      return {rounds: calls + 2, first, peak: Math.max(peak, depth + 2), done: true};
    }
    if (head === 'f') {
      assert.equal(stack.length, 1);
      first ??= depth + 3;
      peak = Math.max(peak, depth + 3);
      if (++calls + 2 > maximum) return {rounds: maximum + 1, first, peak, done: false};
      depth = 0;
      head = stack.pop();
    } else {
      assert(stack.length >= 2);
      const fn = stack.pop();
      let operand = stack.pop();
      for (let i = 0; i < head; ++i) operand = [fn, operand];
      head = operand;
      depth++;
    }
  }
}

// Independent arithmetic hypothesis. Q R denotes the Church numeral
// value(R)^value(Q). At the ground operator, Q X multiplies the uses
// of f in X. Saturate all values to stay below the experimental cap.
function weight(q) {
  if (Number.isInteger(q)) return q;
  const exp = weight(q[0]), base = weight(q[1]);
  if (exp > 19) return maximum;
  return Math.min(maximum, Number(BigInt(base) ** BigInt(exp)));
}
function uses(x) {
  if (x === 'f') return 1;
  return Math.min(maximum, weight(x[0]) * uses(x[1]));
}

const winners = [], laterPeaks = [];
let tried = 0, complete = 0;
for (let total = 4; total <= limit; total++) {
  for (const tree of inputs[total - 3]) {
    const got = run(tree);
    tried++;
    complete += Number(got.done);
    assert.equal(got.rounds, Math.min(maximum + 1, uses(tree) + 2));
    if (got.first < got.peak) laterPeaks.push({tree, total, ...got});
    if (got.done && got.rounds > 100000) winners.push({tree, total, ...got});
  }
}
console.log(JSON.stringify({tried, complete, winners, laterPeaks: laterPeaks.length}));
console.log('Enumeration of syntax through 34 nodes only. Overflow records a prefix.');
