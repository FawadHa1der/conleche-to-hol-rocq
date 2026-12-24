// Finite experiments only. Generate semantic columns together with the
// syntactic information affecting the tests. Compare against direct
// evaluation on a box, including every two-row block up to row signatures.
import assert from 'node:assert/strict'

function box(u, h) {
  if (!u) return [[]]
  return box(u - 1, h).flatMap(xs =>
    Array.from({length: h + 1}, (_, x) => [x, ...xs]))
}

function saturate(xs, u, d) {
  const rows = new Map()
  function put(a, depth, vars, live, forced) {
    if (a[0]) forced = 0 // the zero set is empty
    const key = [depth, vars, live, forced, ...a].join()
    if (!rows.has(key)) rows.set(key, {a, depth, vars, live, forced})
  }
  put(xs.map(() => 0), 0, 0, 0, 0)
  for (let i = 0; i < u; i++) put(xs.map(p => p[i]), 0, 1 << i, 1 << i, 1 << i)
  for (let k = 0; k <= d; k++) {
    if (k) for (const v of [...rows.values()]) {
      if (v.depth === k - 1) put(v.a.map(x => x + 1), k, v.vars, v.live, 0)
    }
    let frontier = 0
    while (rows.size > frontier) {
      const prev = [...rows.values()]
      for (const [i, a] of prev.entries()) for (const [j, b] of prev.entries()) {
        if (Math.max(i, j) < frontier || Math.max(a.depth, b.depth) < k) continue
        const m = a.a.map((x, p) => Math.max(x, b.a[p]))
        const vars = a.vars | b.vars
        put(m, k, vars, a.live | b.live, a.forced | b.forced)
        put(m.map((x, p) => b.a[p] ? x : 0), k, vars,
          b.live | (b.a[0] ? a.live : 0), b.forced)
      }
      frontier = prev.length
    }
  }
  return [...rows.values()]
}

function search(u, d) {
  const h = 2 * d + 2
  const xs = box(u, h)
  const masks = xs.map(p => p.reduce((m, x, i) => x ? m | (1 << i) : m, 0))
  const rows = saturate(xs, u, d)
  for (const r of rows) {
    for (let q = 0; q < xs.length; q++) {
      assert.equal(r.a[q] === 0, r.a[0] === 0 && !(r.forced & masks[q]))
    }
    for (let i = 0; i < u; i++) {
      assert.equal(Boolean(r.live & (1 << i)), xs.every((p, q) => p[i] <= r.a[q]))
      if (!(r.live & (1 << i))) {
        assert.ok(xs.every((_, q) => masks[q] !== (1 << i) || r.a[q] === r.a[0]))
      }
    }
  }

  const signatures = new Map()
  let uniform = 0, rising = 0, cleanPairs = 0, delayed = 0
  const all = (1 << (d + 1)) - 1
  for (const a of rows) {
    const face = xs.findIndex(p => p.every((x, i) => x === (a.forced & (1 << i) ? 0 : h)))
    for (const b of rows) {
      let gap = false, peak = -1, cuts = 0
      for (let q = 0; q < xs.length; q++) {
        const x = a.a[q], y = b.a[q]
        if (x === 0) peak = Math.max(peak, y)
        if (x + b.depth < y) gap = true
        for (let t = x; t <= d && t < y; t++) cuts |= 1 << t
      }
      const base = a.a[0]
      const seed = base ? 0 : b.a[0]
      const free = !base && b.a[face] > seed
      assert.equal(peak, base ? -1 : b.a[face])
      if (free) {
        rising++
        assert.ok(peak >= h && gap && cuts === all)
      } else if (!base) {
        uniform++
        assert.equal(peak, seed)
      }
      const clean = !(b.vars & ~(a.live | b.live))
      const axis = Boolean(b.live & ~a.live)
      if (axis) assert.ok(gap)
      if (clean) {
        cleanPairs++
        assert.equal(gap, axis)
      }
      if (!free && gap && cuts === all) delayed++
      const sig = {base, seed, cuts, gap, axis, clean, free}
      signatures.set(JSON.stringify(sig), sig)
    }
  }

  const cases = [...signatures.values()]
  let cleanBlocks = 0, seeded = 0, grounded = 0
  for (const a of cases) for (const b of cases) {
    const cuts = a.cuts | b.cuts
    const total = cuts === all && (a.gap || b.gap)
    const bound = Math.max(a.seed, b.seed)
    const prefix = n => (cuts & ((1 << n) - 1)) === (1 << n) - 1
    const enabled = (a.axis && prefix(a.base)) || (b.axis && prefix(b.base))
    assert.ok(prefix(bound))
    if (enabled || a.free || b.free) assert.ok(total)
    if (!a.clean || !b.clean) continue
    cleanBlocks++
    assert.equal(total, enabled)
    if (Math.max(a.base, b.base) <= bound) {
      seeded++
      assert.equal(total, a.axis || b.axis)
    }
    if (!a.base && !b.base) {
      grounded++
      assert.equal(total, a.free || b.free)
    }
  }
  return [u, d, rows.length, rows.length ** 2, uniform, rising, cleanPairs, delayed,
    cases.length, cleanBlocks, seeded, grounded]
}

// Raising both parameters together witnesses delayed escape. Neither axis does.
const out = (x, y) => 1 + (y ? Math.max(x, y) : 0)
for (const h of [0, 1, 2, 7, 1009]) {
  assert.equal(out(h, 0), 1)
  assert.equal(out(0, h), h + 1)
  assert.equal(out(h, 1), 1 + Math.max(h, 1))
}
const results = [[1,2], [2,0], [2,1], [2,2], [3,0]].map(([u, d]) => search(u, d))
if (process.argv.includes('--check')) {
  // U,d,columns,pairs,constant nonempty faces,growing faces,clean pairs,
  // delayed collapses,signatures,clean blocks,seeded blocks,grounded blocks
  assert.deepEqual(results, [
    [1,2,28,784,268,96,712,0,27,441,267,169],
    [2,0,11,121,69,52,69,0,5,4,4,4],
    [2,1,77,5929,1776,1612,4285,48,24,81,54,36],
    [2,2,481,231361,58554,38608,198615,840,56,441,267,169],
    [3,0,60,3600,1399,2201,1348,0,5,4,4,4]
  ])
  const sum = i => results.reduce((n, r) => n + r[i], 0)
  console.log(`Checked ${sum(3)} pairs, ${sum(5)} growing faces, ${sum(7)} delayed collapses and ${sum(9)} clean signature pairs.`)
} else console.table(results)
