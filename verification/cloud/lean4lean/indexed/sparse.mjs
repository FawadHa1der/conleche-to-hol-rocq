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

// Search the full finite decision game on the adversaries. Valuations
// giving the same partition have identical value for a minimax solver.
function adaptive(partitions, live, yes) {
  const cache = new Map()
  function cost(group) {
    if (!(group & yes) || !(group & ~yes)) return 0
    if (cache.has(group)) return cache.get(group)
    let best = Infinity
    for (const parts of partitions) {
      if (parts.some(p => (p & group) === group)) continue
      let worst = 0
      for (const p of parts) {
        worst = Math.max(worst, cost(p & group))
        if (worst + 1 >= best) break
      }
      best = Math.min(best, 1 + worst)
    }
    cache.set(group, best)
    return best
  }
  return cost(live)
}
function outputs(d, xs) {
  const u = input(xs), base = Math.max(1, u), shut = imax(1, u)
  const vs = [base]
  for (let w = 0; w <= 2 ** d; ++w) {
    const g = w < 2 ** d ? gates(xs, w) : imax(1 + xs[1], xs[2])
    vs.push(Math.max(base, g), Math.max(shut, g))
  }
  vs.push(u + 1, Math.max(u + 1, imax(xs[0], xs[1])))
  return vs
}
function answers(vs, test) {
  return vs.reduce((mask, v, i) => test(v) ? mask | (1 << i) : mask, 0)
}
for (const d of [1, 2, 3]) {
  const parts = [null, new Map(), new Map(), new Map()]
  let first = 0, second = 0, escape = 0
  const all = 2 ** outputs(d, Array(1 + 2*d).fill(0)).length - 1
  for (const xs of table(1 + 2*d, 3)) {
    const u = input(xs), vs = outputs(d, xs)
    if (u === 0) first |= answers(vs, v => v > 0)
    if (u <= 1) second |= answers(vs, v => v > 1)
    escape |= answers(vs, v => v > u + 1)
    const groups = []
    for (let i = 0; i < vs.length; ++i) groups[vs[i]] = (groups[vs[i]] || 0) | (1 << i)
    const key = groups.filter(Boolean).sort((a,b) => a-b)
    for (let h = Math.max(1, ...xs); h <= 3; h++) parts[h].set(key.join(','), key)
  }
  const rank = first & second, total = rank & escape
  assert.notEqual(rank, total)
  const results = parts.slice(1).map(set => {
    const questions = [...set.values()]
    return [adaptive(questions, all, rank), adaptive(questions, all, total)]
  })
  assert.deepEqual(results, [[Infinity, Infinity], [2 ** d + 2, Infinity], [2 ** d + 2, 2 ** d + 1]])
  console.log({d, results})
}
