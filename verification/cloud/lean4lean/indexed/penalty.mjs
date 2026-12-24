// Independent finite search. No proof files or transcripts are read.
// Evaluate each expression on a full grid. Deduplicate tables within
// each exact (syntax size, successor depth) class before composing.
import assert from 'node:assert/strict'

const imax = (x, y) => y ? Math.max(x, y) : 0
function input([t, ...xs]) {
  let u = 0
  for (let i = 0; i < xs.length; i += 2)
    u = Math.max(u, xs[i], xs[i+1], xs[i] && xs[i+1] ? t : 0)
  return u
}

function game(d, D, size) {
  const arity = 2*d+1, h = D+2, base = h+1
  const grid = Array.from({length: base ** arity}, (_, i) =>
    Array.from({length: arity}, (_, j) => Math.floor(i / base ** j) % base))
  const index = xs => xs.reduceRight((n, x) => x + n*base, 0)
  const u = grid.map(input)
  const line = Array.from({length: base}, (_, x) => index(Array(arity).fill(x)))
  const words = Array.from({length: 2 ** d}, (_, w) =>
    index([0, ...Array.from({length: d}, (_, i) => (w >> i) & 1 ? [1, 0] : [0, 1]).flat()]))
  const stats = {d, D, size, valuations: grid.length, tables: 0, finite: 0,
    numericalOnly: 0, total: 0, naiveErrors: 0}
  function validate(v, dep) {
    const cuts = Array(h).fill(false)
    let escape = false
    for (let i = 0; i < u.length; ++i) {
      if (v[i] > u[i]+dep) escape = true
      for (let k = u[i]; k < h && k < v[i]; ++k) cuts[k] = true
    }
    const numerical = cuts.every(Boolean)
    const total = escape && numerical
    const start = v[1] > 0
    const c = v[line[1]]
    const sweep = t => words.some(w => v[w+t] >= t)
    const calibrated = start && sweep(c+1)
    const unbounded = calibrated || (start && v[line[c]] > c)
    assert.equal(total, calibrated)
    assert.equal(total, start && sweep(dep+2))
    assert.equal(numerical, unbounded)
    for (let k = 1; k <= h; ++k) {
      const rank = cuts.slice(0, k).every(Boolean)
      assert.equal(rank, start && (k <= c || unbounded))
      if (k > 1) assert.equal(rank, start && (v[line[k-1]] >= k || sweep(k)))
    }
    stats.tables++
    if (total) stats.total++
    else if (numerical) stats.numericalOnly++
    else stats.finite++
    if (total !== (start && sweep(3))) stats.naiveErrors++
  }

  const levels = Array.from({length: size+1}, () =>
    Array.from({length: D+1}, () => new Map()))
  function include(n, dep, vec) {
    const bank = levels[n][dep]
    const key = vec.toString('latin1')
    if (!bank.has(key)) {
      validate(vec, dep)
      bank.set(key, vec)
    }
  }
  include(1, 0, Buffer.alloc(grid.length))
  for (let i = 0; i < arity; ++i) include(1, 0, Buffer.from(grid.map(xs => xs[i])))
  for (let n = 2; n <= size; ++n) {
    for (let dep = 0; dep <= D; ++dep) {
      if (dep < D)
        for (const v of levels[n-1][dep].values()) include(n, dep+1, v.map(x => x+1))
      for (let left = 1; left < n-1; ++left) {
        for (let rightDepth = 0; rightDepth <= D; ++rightDepth)
          for (const a of levels[left][dep].values())
            for (const b of levels[n-1-left][rightDepth].values()) {
              const out = Math.max(dep, rightDepth)
              include(n, out, a.map((x, i) => Math.max(x, b[i])))
              include(n, out, a.map((x, i) => imax(x, b[i])))
            }
      }
    }
  }
  console.log(stats)
  return stats
}

const stats = [game(1, 3, 8), game(2, 2, 6)]

// Hiding a large offset behind a guard defeats calibration from
// the origin alone. Each pair agrees through height D+1 but separates
// at [D+2, 1, 0]. The two origins are always one.
for (const D of [1, 2, 3, 7, 17]) {
  const blocked = xs => Math.max(1, imax(input(xs)+D, input(xs)))
  const open = xs => Math.max(blocked(xs), imax(xs[0], xs[1]))
  assert.equal(blocked([0, 0, 0]), 1)
  for (let t = 0; t <= D+1; ++t)
    for (let p = 0; p <= D+1; ++p)
      for (let n = 0; n <= D+1; ++n)
        assert.equal(blocked([t, p, n]), open([t, p, n]))
  assert.equal(blocked([D+2, 1, 0]), D+1)
  assert.equal(open([D+2, 1, 0]), D+2)
}

if (process.argv.includes('--check')) {
  assert.deepEqual(stats, [
    {d: 1, D: 3, size: 8, valuations: 216, tables: 2490, finite: 635,
      numericalOnly: 355, total: 1500, naiveErrors: 234},
    {d: 2, D: 2, size: 6, valuations: 3125, tables: 1559, finite: 634,
      numericalOnly: 358, total: 567, naiveErrors: 84}
  ])
}
