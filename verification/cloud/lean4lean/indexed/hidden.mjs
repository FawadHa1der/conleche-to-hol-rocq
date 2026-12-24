// Exhaust the finite decision game independently of the Rocq witnesses.
// A query returns only the rank of a single unknown expression.
import assert from 'node:assert/strict'

function box(u, h) {
  if (!u) return [[]]
  return box(u - 1, h).flatMap(xs => Array.from({length:h + 1}, (_, i) => [...xs, i]))
}
function saturate(xs, u, depth, imax) {
  const seen = new Map()
  const add = v => seen.set(v.join(), v)
  add(xs.map(() => 0))
  for (let i = 0; i < u; i++) add(xs.map(x => x[i]))
  for (let d = 0; d <= depth; d++) {
    if (d) for (const v of [...seen.values()]) add(v.map(x => x + 1))
    let prev = 0
    while (seen.size > prev) {
      const vs = [...seen.values()]
      for (const a of vs.slice(prev)) for (const b of vs) {
        const m = a.map((x, i) => Math.max(x, b[i]))
        add(m)
        if (imax) {
          add(m.map((z, i) => a[i] ? z : 0))
          add(m.map((z, i) => b[i] ? z : 0))
        }
      }
      prev = vs.length
    }
  }
  return seen
}

function experiment(u, d) {
  const h = d + 2
  const grid = box(u, h)
  const loc = x => x.reduce((i, a) => i * (h + 1) + a, 0)
  const all = saturate(grid, u, d, true)
  const simple = saturate(grid, u, d, false)
  const columns = [...all.values()]
  const yes = columns.map(v => simple.has(v.join()))
  // Check the upper strategy against the two saturated grammars.
  for (const [i,v] of columns.entries()) {
    const c = d ? v[0] : 0
    const high = d ? h : 1
    const replies = Array.from({length:u}, (_, j) =>
      v[loc(Array.from({length:u}, (_, k) => j === k ? high : 0))])
    const probe = b => v[loc(replies.map(x =>
      x < high ? b + 1 : b - Math.min(c, x - high)))] <= b
    assert.equal((d < 2 || probe(c)) && probe(c + 1), yes[i])
  }
  const initial = columns.map((_,i) => i)
  const tests = grid.map((_,i) => i)
  // Memoized exhaustive adaptive search over the remaining candidates.
  // Discard constant questions and homogeneous answers.
  function search(queries) {
    const memo = new Map()
    function win(ids, budget) {
      if (ids.every(i => yes[i] === yes[ids[0]])) return true
      if (!budget) return false
      const key = [budget,...ids].join()
      if (memo.has(key)) return memo.get(key)
      for (const q of queries) {
        const parts = new Map()
        for (const i of ids) {
          const reply = columns[i][q]
          if (!parts.has(reply)) parts.set(reply, [])
          parts.get(reply).push(i)
        }
        if (parts.size === 1) continue
        const groups = [...parts.values()].sort((a,b) => b.length - a.length)
        if (groups.every(group => win(group, budget - 1))) {
          memo.set(key, true)
          return true
        }
      }
      memo.set(key, false)
      return false
    }
    for (let n = 0; n <= 6; n++) if (win(initial,n)) return n
    return null
  }
  const restricted = tests.filter(q => grid[q].every(x => x < h))
  // Test collisions even when every restricted valuation may be asked.
  const labels = new Map()
  let collision = false
  for (const i of initial) {
    const key = restricted.map(q => columns[i][q]).join()
    if (labels.has(key) && labels.get(key) !== yes[i]) collision = true
    labels.set(key,yes[i])
  }
  return [u,d,all.size,simple.size,search(tests),collision]
}

const rows = [[1,0],[1,1],[1,2],[1,3],[2,0],[3,0],[2,1],[2,2]].map(args => experiment(...args))
if (process.argv.includes('--check')) {
  // Arity, depth, total and imax-free columns, minimum calls, collision below h.
  assert.deepEqual(rows, [
    [1,0,2,2,0,false], [1,1,6,5,2,false], [1,2,14,9,3,false], [1,3,28,14,3,false],
    [2,0,6,4,3,true], [3,0,35,8,4,true], [2,1,52,13,4,true], [2,2,373,29,5,true]
  ])
  console.log('Eight finite recognition games passed across 516 columns.')
} else console.table(rows)
