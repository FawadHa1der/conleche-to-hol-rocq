// Finite experiment, independent of Rocq and orbit.mjs. Compare full
// tables, observable cutoffs, and stability under adjoining more tables.
import assert from 'node:assert/strict'

const bound = 16
const nodes = 11
const range = f => Array.from({length: bound + 1}, (_, i) => f(i))
const zero = range(() => 0)
const variable = range(i => i)
const tables = Array.from({length: nodes + 1}, () => new Map())
const keep = (n, a) => tables[n].set(a.join(','), a)
keep(1, zero)
keep(1, variable)
for (let n = 2; n <= nodes; n++) {
  for (const a of tables[n - 1].values()) keep(n, a.map(x => x + 1))
  for (let k = 1; k < n - 1; k++) {
    for (const a of tables[k].values()) for (const b of tables[n-1-k].values()) {
      const c = range(i => Math.max(a[i], b[i]))
      keep(n, c)
      keep(n, range(i => b[i] === 0 ? 0 : c[i]))
    }
  }
}

const fs = [...new Map(tables.flatMap(m => [...m])).values()]
// Raw closure including every smaller rank. Hitting bound only
// certifies reachability up to that point.
function run(a, b, start = 0) {
  let hi = start
  for (let i = 0; i <= hi && hi < bound; ++i) hi = Math.max(hi, a[i], b[i])
  return Math.min(hi, bound)
}
const barriers = f => f.reduce((m, y, x) => y <= x ? m | (1 << x) : m, 0)
const first = mask => mask ? 31 - Math.clz32(mask & -mask) : bound
const mask = fs.map(barriers)
const plain = fs.map(f => run(f,zero))
const seeded = fs.map(f => run(f,zero,1))
const outcomes = fs.map(f => fs.map(g => run(f,g)))
const pairs = { tested:0, plainMatches:0, separated:0, stable:0 }
for (let i = 0; i < fs.length; i++) for (let j = i; j < fs.length; j++) {
  pairs.tested++
  assert.equal(first(mask[i] & mask[j]), outcomes[i][j])
  const stable = outcomes[i].every((x,k) => x === outcomes[j][k])
  assert.equal(stable, mask[i] === mask[j])
  assert.equal(stable, plain[i] === plain[j] && seeded[i] === seeded[j])
  if (plain[i] === plain[j]) pairs.plainMatches++
  if (plain[i] === plain[j] && !stable) pairs.separated++
  if (stable) pairs.stable++
}

const triples = { tested:0, needTwo:0, fullTableNeedsThree:0, fragileSingles:0 }
for (let i = 0; i < fs.length; i++) for (let j = i+1; j < fs.length; j++) {
  for (let k = j+1; k < fs.length; k++) {
    triples.tested++
    const a = mask[i], b = mask[j], c = mask[k], full = a & b & c
    assert.ok((a & b) === full || (b & c) === full || (a & c) === full)
    if (a !== full && b !== full && c !== full) {
      triples.needTwo++
      if ([i,j,k].some(h => plain[h] === first(full))) triples.fragileSingles++
    }
    // A transfer is indispensable in the full table exactly when
    // it wins strictly at some input.
    let winners = 0
    for (let t = 0; t <= bound; t++) {
      const x = fs[i][t], y = fs[j][t], z = fs[k][t]
      if (x > y && x > z) winners |= 1
      if (y > x && y > z) winners |= 2
      if (z > x && z > y) winners |= 4
    }
    if (winners === 7) triples.fullTableNeedsThree++
  }
}

// Negative control beyond the grammar. A monotone table can have
// non-contiguous positive barriers, defeating the two initial tests.
const jump = range(i => i === 2 ? 3 : i)
assert.equal(run(variable,zero),run(jump,zero))
assert.equal(run(variable,zero,1),run(jump,zero,1))
assert.equal(run(variable,zero,2),2)
assert.equal(run(jump,zero,2),3)
const totals = { tables:fs.length, plain:new Set(plain).size, profiles:new Set(mask).size,
  pairs, triples }
if (process.argv.includes('--check')) {
  assert.deepEqual(totals, { tables:155, plain:12, profiles:20,
    pairs:{tested:12090, plainMatches:5884, separated:197, stable:5687},
    triples:{tested:608685, needTwo:13618, fullTableNeedsThree:12435, fragileSingles:0} })
  console.log('Context tests passed on 155 tables, 12090 pairs and 608685 distinct triples.')
} else {
  console.log(JSON.stringify(totals, null, 2))
}
