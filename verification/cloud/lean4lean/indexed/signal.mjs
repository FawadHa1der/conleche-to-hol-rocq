// Independent finite grid for Signal.v. Evaluate all six coordinates,
// allowing contradictory polarities, non-Boolean values and the empty
// formula. No Rocq artifacts or level search implementation are used.
import assert from 'node:assert/strict'

const formulas = 1 << 16
const imax = (a, b) => b === 0 ? 0 : Math.max(a, b)
const bit = m => 31 - Math.clz32(m & -m)

// Each clause is a subset of four literals, each CNF a subset of clauses.
// Mark CNFs satisfied by each of the four assignments, directly.
const sat = new Uint8Array(formulas)
for (const a of [false, true]) for (const b of [false, true]) {
  let failed = 0
  for (let c = 0; c < 16; c++) {
    const ok = ((c & 1) && a) || ((c & 2) && !a) ||
      ((c & 4) && b) || ((c & 8) && !b)
    if (!ok) failed |= 1 << c
  }
  for (let f = 0; f < formulas; f++) if (!(failed & f)) sat[f]++
}

// Evaluate from innermost to outermost clause. Keeping each intermediate
// value gives all 65536 formula outputs for the current valuation.
function grid(cap) {
  const hits = new Uint8Array(formulas)
  const gain = new Int8Array(formulas).fill(-1)
  const gates = new Uint8Array(formulas)
  const clause = new Uint8Array(16)
  const points = (cap + 1) ** 6
  for (let n = 0; n < points; n++) {
    let z = n
    function coordinate() {
      const i = z % (cap + 1)
      z = Math.floor(z / (cap + 1))
      return i
    }
    const signal = coordinate()
    const literals = [coordinate(), coordinate(), coordinate(), coordinate()]
    const t = coordinate()
    const [p, q, r, s] = literals
    const low = Math.max(t, p, q, r, s,
      imax(imax(signal, p), q), imax(imax(signal, r), s))
    for (let c = 1; c < 16; c++)
      clause[c] = Math.max(literals[bit(c)], clause[c & (c - 1)])
    gates[0] = signal
    for (let f = 1; f < formulas; f++)
      gates[f] = imax(gates[f & (f - 1)], clause[bit(f)])
    for (let f = 0; f < formulas; f++) {
      const high = Math.max(t + 1, gates[f])
      gain[f] = Math.max(gain[f], high - low)
      if (low < high) hits[f] |= (1 << high) - (1 << low)
    }
  }
  const counts = [0, 0, 0, 0]
  for (let f = 0; f < formulas; f++) {
    assert.equal(hits[f], (1 << (cap + 1)) - 1)
    // A stronger finite observation than simply testing for escape.
    const predicted = f === 0 ? cap : sat[f] ? cap - 1 : 1
    assert.equal(gain[f], Math.max(1, predicted))
    counts[gain[f]]++
  }
  return {cap, points, counts}
}

const results = [0, 1, 2, 3].map(grid)
assert.deepEqual(results.map(r => r.counts), [
  [0, 65536, 0, 0], [0, 65536, 0, 0],
  [0, 65535, 1, 0], [0, 53376, 12159, 1]
])
if (process.argv.includes('--check')) {
  console.log('All 65536 CNFs crossed every tested cut. At cap 3 escape agreed with SAT.')
} else {
  console.log(results)
}
