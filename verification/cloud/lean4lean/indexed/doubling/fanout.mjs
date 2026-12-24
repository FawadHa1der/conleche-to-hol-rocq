// Experimental extension beyond Doubling.v. An operator uses its argument once
// at the end of a sequence of calls to earlier operators. For a given number
// of calls, choose the most expensive earlier operator at every site.
// Charge 1 per declaration and 1 per call, including those under lambdas.
import assert from 'node:assert/strict'

const limit = 41
const best = [{ work: 0, widths: [] }]
const queries = []
for (let size = 1; size <= limit; ++size) {
  let winner = { work: 1, widths: [0] }
  let probe = { work: 0 }
  for (let d = 1; d < size; ++d) {
    // Put d calls in the submitted expression, paying no new declaration.
    const table = best[size - d]
    if (d * table.work > probe.work)
      probe = { work: d * table.work, widths: table.widths, calls: d }
    // Or put d calls inside one additional declaration.
    const prev = best[size - d - 1]
    if (prev.work && 1 + d * prev.work > winner.work)
      winner = { work: 1 + d * prev.work, widths: [...prev.widths, d] }
  }
  best.push(winner)
  queries.push(probe)
}

// Independently enumerate every positive composition chain up to the cutoff.
// For any fixed chain, all available final sites can use its top operator.
let tried = 0
const maxima = new Array(limit).fill(0)
function visit(remaining, work) {
  ++tried
  for (let left = 1; left <= remaining; ++left) {
    const i = limit - remaining + left - 1
    if (left * work > maxima[i]) maxima[i] = left * work
  }
  for (let copies = 1; copies + 2 <= remaining; ++copies)
    visit(remaining - copies - 1, 1 + copies * work)
}
visit(limit - 1, 1)
assert.deepEqual(maxima, queries.map(q => q.work))
assert.equal(maxima.findIndex(w => w >= 100_000) + 1, limit)
assert.deepEqual(maxima.slice(-2), [96_596, 128_340])

// Expand an explicit call stack rather than pricing the winning chain.
const { widths, calls } = queries.at(-1)
assert.equal(calls + widths.reduce((s, d) => s + 1 + d, 0), limit)
const pending = Array(calls).fill(widths.length - 1)
let delta = 0
while (pending.length > 0) {
  const j = pending.pop()
  ++delta
  for (let i = 0; i < widths[j]; ++i) pending.push(j - 1)
}
assert.equal(delta, maxima.at(-1))
console.log(JSON.stringify({ tried, size: limit, widths, calls, delta }))
