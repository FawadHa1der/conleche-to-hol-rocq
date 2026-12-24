// Finite semantics only. No declaration checker or proof dependencies.
// Exhaust the value columns at bounded depth, then compare all ordered
// input/output pairs. The tall points below are regression tests, not
// a decision procedure for unbounded transfer.
import assert from 'node:assert/strict'

function grid(u, h) {
  if (!u) return [[]]
  return grid(u-1, h).flatMap(tail =>
    Array.from({length:h+1}, (_,i) => [i,...tail]))
}
function columns(points,u,d) {
  const rows = new Map()
  const insert = a => rows.set(a.join(),a)
  insert(points.map(() => 0))
  for (let i=0; i<u; i++) insert(points.map(p => p[i]))
  for (let depth=0; depth<=d; depth++) {
    if (depth) for (const a of [...rows.values()]) insert(a.map(x => x+1))
    let before
    do {
      before = rows.size
      const batch = [...rows.values()]
      for (const a of batch) for (const b of batch) {
        const m = a.map((x,i) => Math.max(x,b[i]))
        insert(m)
        insert(m.map((x,i) => b[i] ? x : 0))
      }
    } while (rows.size !== before)
  }
  return [...rows.values()]
}

function search(u,d) {
  const xs = grid(u,d+2)
  const axes = Array.from({length:u}, (_,j) =>
    xs.findIndex(p => p.every((x,i) => x === Number(i === j))))
  const heights = [1,2,7,1009]
  const tests = xs.concat(axes.flatMap(q => heights.map(h => xs[q].map(x => h*x))))
  const rows = columns(tests,u,d)
  let yes = 0, origin = 0, needsOrigin = 0, axis = 0
  for (const input of rows) for (const output of rows) {
    const hit = q => input[q] === 0 && output[q] > 0
    const observed = xs.some((_,q) => hit(q))
    const singleton = axes.some(hit)
    assert.equal(observed,hit(0) || singleton)
    if (!observed) continue
    yes++
    if (hit(0)) {
      origin++
      if (!singleton) needsOrigin++
    } else {
      const good = axes.some((q,i) => hit(q) && heights.every((h,k) => {
        const j = xs.length + heights.length*i + k
        return input[j] === 0 && output[j] >= h
      }))
      assert.ok(good)
      axis++
    }
  }
  assert.equal(yes,origin+axis)
  return [u,d,rows.length,rows.length**2,yes,origin,needsOrigin,axis]
}

// The valid one-row numerical control 0 -> 1 crosses exactly cut 0.
// A positive origin thus cannot be used as evidence of collapse.
const constant = b => 0 <= b && b < 1
assert.deepEqual([0,1,2].map(constant),[true,false,false])
const results = [[1,2],[2,0],[2,1],[2,2],[3,0]].map(([u,d]) => search(u,d))
if (process.argv.includes('--check')) {
  // U, d, columns, pairs, hits, hits at origin, origin only, hits away from origin only
  assert.deepEqual(results, [
    [1,2,14,196,49,45,36,4],
    [2,0,6,36,17,0,0,17],
    [2,1,52,2704,973,676,234,297],
    [2,2,373,139129,40664,33222,18532,7442],
    [3,0,35,1225,793,0,0,793]
  ])
  const total = col => results.reduce((n,r) => n+r[col],0)
  console.log(`Checked ${total(3)} pairs, ${total(4)} zero crossings, ${total(7)} crossings without an origin hit.`)
} else console.table(results)
