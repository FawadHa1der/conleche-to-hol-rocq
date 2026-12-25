// Independent finite experiment for the neutral residual length bound.
// Rows are in chronological order. A null row is an assumption. A body
// and a query each cost one unit per occurrence, even for repeated names.
// No Rocq or LeanPort code runs here. We model only head expansion.
import assert from 'node:assert/strict'

const budget = (rows, w) => rows.reduce((n, body) => n + 1 + (body?.length ?? 0), w.length)
function run(rows, w, rounds = Infinity) {
  const pending = [...w].reverse()
  let d = 0
  while (pending.length) {
    if (d === rounds) return null
    const v = rows[pending.at(-1)]
    if (v === null) break
    pending.pop()
    for (let j = v.length; j > 0; --j) pending.push(v[j-1])
    d++
  }
  return {d, r: pending.reverse()}
}

// Optimize over powers of the preceding definition. Each new row
// absorbs the previous query as its body, leaving i uses of its name.
const peak = [0], uses = [0]
for (let n = 1; n <= 48; ++n) {
  peak[n] = 0
  uses[n] = 0
  for (let i = 1; i < n; ++i) {
    const d = i * (1 + peak[n - i - 1])
    if (d > peak[n]) { peak[n] = d; uses[n] = i }
  }
}
function optimum(n) {
  if (!n) return {rows: [], w: []}
  const i = uses[n], {rows, w} = optimum(n - i - 1)
  rows.push(w)
  return {rows, w: Array(i).fill(rows.length - 1)}
}
function bound(n, m) { return peak[m ? n - 1 - m : n] }

// Full expansion score after replacing each assumption by the identity.
function pay(scores, w) {
  let sum = 0
  for (const i of w) sum += scores[i]
  return sum
}
function words(n, left, visit, w = []) {
  visit(w)
  if (!left) return
  for (let i = 0; i < n; ++i) {
    w.push(i)
    words(n, left - 1, visit, w)
    w.pop()
  }
}

// Unlike a fixed body-length cutoff, this visits every well-scoped
// table and query of total size <= 10, including unused definitions.
const N = 10, rows = [], scores = []
const best = Array.from({length: N+1}, () => Array(N+1).fill(-1))
const stats = {tables: 0, queries: 0, stopped: 0, cells: 0, witnesses: 0}
function search(size) {
  stats.tables++
  words(rows.length, N - size, w => {
    const {d, r} = run(rows, w), n = size + w.length, m = r.length
    stats.queries++
    if (m) stats.stopped++
    assert.ok(!m || m + 1 <= n)
    assert.equal(pay(scores, w), d + pay(scores, r))
    if (d > bound(n, m)) throw Error(JSON.stringify({rows, w, d, r, n}))
    best[n][m] = Math.max(best[n][m], d)
  })
  if (size === N) return
  function extend(row) {
    rows.push(row)
    scores.push(1 + pay(scores, row ?? []))
    search(size + 1 + (row?.length ?? 0))
    scores.pop()
    rows.pop()
  }
  extend(null)
  words(rows.length, N - size - 1, extend)
}
search(0)
for (let n = 0; n <= N; ++n) for (let m = 0; m <= N; ++m) {
  if (!m || m < n) {
    assert.equal(best[n][m], bound(n, m))
    stats.cells++
  } else assert.equal(best[n][m], -1)
}

// Witness every feasible (size, length) cell through 48 independently
// of the exhaustive search. The first terminal protects the whole tail.
for (let n = 0; n <= 48; ++n) for (let m = 0; m === 0 || m < n; ++m) {
  const {rows, w} = optimum(m ? n - m - 1 : n)
  const r = Array(m).fill(rows.length)
  if (m) rows.push(null)
  w.push(...r)
  assert.equal(budget(rows, w), n)
  assert.deepEqual(run(rows, w), {d: bound(n, m), r})
  stats.witnesses++
}

// A neutral head needs one more round after the d expansions. This
// models the policy limits at sufficient fuel, not declaration checking.
const normal = 100000, eager = 1000000
const power = [0, 2, 3, 3, 4, 4, 4, 4, 4].map((copies, i) => Array(copies).fill(i-1))
power.push(null)
assert.equal(peak[40], 96596)
assert.equal(peak[41], 128340)
assert.ok(peak[40] < normal && normal <= peak[41] && peak[41] < eager)
const lengths = [...Array.from({length: 32}, (_, i) => i+1), 64, 128, 1024, 16384]
for (const m of lengths) {
  const r = [9, ...Array.from({length: m-1}, (_, i) => (i*7 + 8) % 10)]
  const w = [8, 8, 8, 8, ...r]
  assert.equal(budget(power, w), 42 + m)
  assert.equal(run(power, w, normal), null)
  assert.equal(run(power, w, peak[41]), null)
  assert.deepEqual(run(power, w, peak[41] + 1), {d: peak[41], r})
  assert.deepEqual(run(power, w, eager), {d: peak[41], r})
  assert.equal(bound(42 + m, m), peak[41])
  assert.equal(bound(41 + m, m), peak[40])
}

// Negative controls. Charging an assumption for an empty residual
// discounts actual work. Counting distinct query names loses repetitions.
assert.ok(run([[]], [0]).d > peak[2 - 1])
assert.ok(run([[], null], [0, 0, 1]).d > bound(2 + new Set([0, 0, 1]).size, 1))
// Residual length is not its erased expansion score. Subtracting that
// score from the syntax budget overcharges a shared definition.
const shared = [[], [0, 0], null], q = [1, 1, 2, 1], erased = [1, 3, 1]
const {d, r} = run(shared, q), n = budget(shared, q)
assert.deepEqual({d, r, n}, {d: 6, r: [2, 1], n: 9})
assert.ok(d + r.length < pay(erased, q))
assert.ok(d > peak[n - 1 - pay(erased, r)])
assert.equal(d, bound(n, r.length))
console.log(JSON.stringify({...stats, switchSize: 43, expansions: peak[41], rounds: peak[41] + 1,
  normalFits: peak[41] < normal, eagerFits: peak[41] < eager, lengths: lengths.length,
  maxLength: lengths.at(-1)}))
