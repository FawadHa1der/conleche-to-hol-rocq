// Evaluate finite rank tables directly. A marked gate hides the
// signal unless every literal is present. No Rocq output is used.
import assert from 'node:assert/strict'

const imax = (x, y) => y === 0 ? 0 : Math.max(x, y)
function input(xs) {
  let u = 0
  for (let i = 1; i < xs.length; i += 2) {
    const p = xs[i], n = xs[i + 1]
    u = Math.max(u, p, n, imax(imax(xs[0], p), n))
  }
  return u
}
function gates(xs, word) {
  let y = xs[0]
  for (let i = (xs.length - 3) / 2; i >= 0; --i)
    y = imax(y, xs[1 + 2 * i + (word >> i & 1 ? 0 : 1)])
  return y
}
function *table(n, height) {
  if (!n) { yield []; return }
  for (const row of table(n - 1, height))
    for (let x = 0; x <= height; ++x) yield [...row, x]
}

let rows = 0, comparisons = 0, disclosures = 0, ambiguous = 0
for (const [d, bound] of [[0, 3], [1, 4], [2, 4], [3, 3], [4, 3], [5, 2]]) {
  const count = 2 ** d
  const pairs = Array.from({length: count}, () => 0)
  for (const xs of table(1 + 2*d, bound)) {
    rows++
    const u = input(xs), baseline = Math.max(u, 1)
    assert.ok(u > 1 || baseline <= 1)
    let split = 0, withoutInput = 0, winner
    for (let w = 0; w < count; w++) {
      const g = gates(xs, w)
      comparisons++
      if (g > 1) withoutInput++
      const v = Math.max(g, baseline)
      if (v === baseline) continue
      winner = w
      split++
      if (u <= 1 && v > 1) pairs[w]++
    }
    if (withoutInput > 1) ambiguous++
    assert.ok(split <= 1)
    if (split) {
      disclosures++
      assert.ok(xs[0] >= 2)
      for (let i = 0; i < d; ++i) {
        assert.equal(xs[1 + 2*i] > 0, Boolean(winner >> i & 1))
        assert.equal(xs[2 + 2*i] > 0, !Boolean(winner >> i & 1))
      }
    }
  }
  assert.ok(pairs.every(n => n === bound - 1))
}
const stats = {rows, comparisons, disclosures, ambiguous}
console.log(stats)
if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {rows: 458929, comparisons: 10006834, disclosures: 446, ambiguous: 406587})
}
