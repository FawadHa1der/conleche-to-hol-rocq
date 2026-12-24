// Independent finite comparison for fixed lists of valuations. This
// checks level triples only. Motives, minors and typing are outside it.
import assert from 'node:assert/strict'

function assignments(u, height) {
  const n = height + 1
  const points = Array.from({length: n ** u}, (_, k) =>
    Array.from({length:u}, (_, j) => Math.floor(k / n ** j) % n))
  assert.ok(points.length < 31) // Bit masks below use signed 32-bit words.
  return points
}

// Generate the possible value columns on a finite grid, retaining only
// the first occurrence of each column. At each depth, saturate under
// max and both orders of imax before permitting another successor.
// imax(e,0) can pad the syntax of any expression to higher depth by
// taking its maximum with this semantically zero term.
function columns(points, u, depth) {
  const values = [], known = new Set()
  function add(col) {
    const id = col.join(',')
    if (known.has(id)) return
    known.add(id)
    values.push(col)
  }
  add(points.map(() => 0))
  for (let i = 0; i < u; i++) add(points.map(p => p[i]))
  let cursor = 0
  for (let d = 0; d <= depth; d++) {
    if (d) for (const col of values.slice()) add(col.map(x => x+1))
    for (; cursor < values.length; cursor++) {
      const a = values[cursor]
      for (let j = 0; j < cursor; j++) {
        const b = values[j]
        const max = a.map((x,i) => Math.max(x, b[i]))
        add(max)
        add(max.map((x,i) => a[i] ? x : 0))
        add(max.map((x,i) => b[i] ? x : 0))
      }
    }
  }
  return values
}

function count(x) {
  let n = 0
  while (x) { x &= x-1; n++ }
  return n
}

// Each rejected triple must be distinguishable from a particular
// accepted triple. For matching selectors use (v,v,v) and for crossed
// selectors use (0,0,0). Hitting all such disagreement sets also
// suffices by evaluating the condition pointwise.
function obligations(cols) {
  const diff = cols.map(a => cols.map(b =>
    a.reduce((s,x,i) => x === b[i] ? s : s | (1 << i), 0)))
  const match = new Set(), cross = new Set()
  for (let v = 0; v < cols.length; v++) {
    for (let j = 0; j < cols.length; j++) {
      for (let w = 0; w < cols.length; w++) {
        if (v !== j || v !== w) match.add(diff[v][j] | diff[v][w])
        if (v || j || w) cross.add(diff[0][v] | diff[0][j] | diff[0][w])
      }
    }
  }
  return [match, cross]
}

// Drop supersets and recursively branch on a remaining disagreement.
// Branches are disjoint because earlier choices are excluded.
function solve(masks, available) {
  const keep = []
  for (const m of [...masks].sort((x,y) => count(x)-count(y))) {
    assert.ok(m)
    if (!keep.some(k => (k & m) === k)) keep.push(m)
  }
  function visit(rest, free) {
    if (!rest.length) return [0,1]
    let best = Infinity, ways = 0, choices = rest[0] & free
    while (choices) {
      const p = choices & -choices
      free ^= p
      choices ^= p
      const [n,k] = visit(rest.filter(m => !(m & p)), free)
      if (1+n < best) { best = 1+n; ways = k }
      else if (1+n === best) ways += k
    }
    return [best, ways]
  }
  return visit(keep, available)
}

function run(u,d) {
  const h = d+2, points = assignments(u,h)
  const cols = columns(points,u,d)
  const [match, cross] = obligations(cols)
  const all = (1 << points.length)-1
  const [m, a] = solve(match, all), [c, b] = solve(cross, all)
  let raised = 0, ones = 0
  points.forEach((xs,i) => {
    const heights = xs.filter(x => x === h).length
    if ((heights === 1 && xs.every(x => x <= 1 || x === h)) ||
        (d === 1 && !i) || (d >= 2 && xs.every(x => x <= 1))) raised |= 1 << i
    if (u+d && xs.every(x => x === 1)) ones |= 1 << i
  })
  assert.equal(m, count(raised))
  assert.equal(c, count(ones))
  for (const s of match) assert.ok(s & raised)
  for (const s of cross) assert.ok(s & ones)
  assert.equal(b, h ** u) // every all-positive singleton, or just the empty list
  if (u === 2) {
    const dispersed = (1 << 1) | (1 << (h+1)) // (1,0) and (0,1)
    for (const s of cross) assert.ok(s & dispersed)
    assert.ok([...match].some(s => !(s & dispersed)))
  }
  return [u,d,cols.length,m,a,c,b]
}

const results = [0,1,2].flatMap(d => [0,1,2].map(u => run(u,d)))
if (process.argv.includes('--check')) {
  // Each row records U, d, distinct columns, minimum matching size,
  // number of matching minimizers, minimum crossed size, crossed count.
  assert.deepEqual(results, [
    [0,0,1,0,1,0,1], [1,0,2,1,2,1,2], [2,0,6,4,4,1,4],
    [0,1,2,1,1,1,1], [1,1,6,2,2,1,3], [2,1,52,5,4,1,9],
    [0,2,3,1,1,1,1], [1,2,14,3,2,1,4], [2,2,373,8,4,1,16]
  ])
  const triples = results.reduce((n,r) => n + r[2]**3, 0)
  console.log(`Both selector cases passed for ${triples} level triples across nine grids. At U=2, d=2, matched and crossed minima were 8 and 1.`)
} else console.table(results)
