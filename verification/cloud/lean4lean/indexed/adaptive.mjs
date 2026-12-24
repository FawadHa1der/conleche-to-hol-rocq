// Independent finite minimax search for the matched-selector level gate.
// The oracle returns the three numerical evaluations at one assignment.
// Only successor depth zero, arities through three, and deterministic
// worst-case query counts are considered. This is experimental evidence,
// separate from the Rocq theorems. No syntax, typing or admission oracle.
//
// A diagonal input (e,e,e) must be accepted. If (f,f,f) follows the same
// transcript, so does (e,f,e). Therefore every pair of inequivalent columns
// must separate on diagonal inputs. Conversely a separating decision tree
// suffices: stop with rejection as soon as the three numbers differ.

import assert from 'node:assert/strict'

// Positive ranks can be compressed in increasing order without changing
// equality or zero. Zero, max and imax commute with this compression.
// For three parameters the unrestricted search can therefore use 0..3.
function points(u) {
  const out = []
  for (let k = 0; k < (u+1)**u; k++) {
    const q = Array.from({length:u}, (_, i) => Math.floor(k/(u+1)**i) % (u+1))
    if (q.every(x => x <= 1 || q.includes(x-1))) out.push(q)
  }
  return out
}

// Work on the full domain even when the search may only use queries of
// height two. Close the semantic columns under all depth-zero operations.
// The growing queue allows unbounded expression size.
function saturate(u, grid) {
  const rows = [], known = new Set()
  function add(r) {
    const key = r.join(',')
    if (known.has(key)) return
    known.add(key)
    rows.push(r)
  }
  add(grid.map(() => 0))
  for (let j=0; j<u; j++) add(grid.map(xs => xs[j]))
  for (let i=0; i<rows.length; i++) {
    const a = rows[i]
    for (let j=0; j<i; j++) {
      const b = rows[j], m = a.map((x,k) => Math.max(x,b[k]))
      add(m)
      add(m.map((x,k) => a[k] === 0 ? 0 : x))
      add(m.map((x,k) => b[k] === 0 ? 0 : x))
    }
  }
  return rows
}

// Test every possible first query and recursively require success for
// every answer. A failing subtree refutes that query. Trying balanced
// queries first affects only which witness is printed. Cache by both
// remaining depth and the surviving columns.
function solve(rows, allowed) {
  const memo = new Map()
  function search(left, depth) {
    if (left.length === 1) return {leaf:left[0]}
    if (!depth) return null
    const key = depth + ':' + left.join(',')
    if (memo.has(key)) return memo.get(key)
    const choices = allowed.map(q => {
      const groups = []
      for (const i of left) (groups[rows[i][q]] ??= []).push(i)
      const worst = Math.max(...groups.filter(Boolean).map(g => g.length))
      return {q, groups, worst}
    }).filter(c => c.worst < left.length).sort((a,b) => a.worst-b.worst)
    for (const {q,groups} of choices) {
      const branches = []
      if (groups.every((g,r) => (branches[r] = search(g, depth-1)) !== null)) {
        const tree = {q, branches}
        memo.set(key,tree)
        return tree
      }
    }
    memo.set(key,null)
    return null
  }
  const start = rows.map((_,i) => i)
  for (let depth=0; depth<=allowed.length; depth++) {
    const tree = search(start,depth)
    if (tree) return {tree, depth}
  }
  throw new Error('No separating tree')
}

// Replay the resulting tree on all ordered triples, off diagonal too.
function validate(rows, tree, allowed) {
  let worst = 0
  for (const v of rows) for (const j of rows) for (const w of rows) {
    let t = tree, steps = 0
    while (t.q !== undefined) {
      steps++
      const q = t.q
      assert.ok(allowed.includes(q))
      if (v[q] !== j[q] || v[q] !== w[q]) break
      t = t.branches[v[q]]
      assert.ok(t)
    }
    if (t.leaf !== undefined) assert.equal(rows[t.leaf],v)
    assert.equal(t.leaf !== undefined, v === j && v === w)
    worst = Math.max(worst,steps)
  }
  return worst
}

function twoParameterCheck(rows, grid) {
  // Directly replay the three-query rule from TwinAdaptive. For a lone
  // positive coordinate, use its compressed representative of rank one.
  const at = s => grid.findIndex(q => q.join('') === s)
  const A = at('10'), B = at('01'), C = at('21'), D = at('12')
  const codes = rows.map(r => [r[A],r[B],r[r[A] ? D : C]].join(','))
  assert.equal(new Set(codes).size,rows.length)
  // The five nonzero columns return one of the two parameter values.
  // This also checks the binary transcript bound for a two-query tree.
  const five = rows.slice(1)
  assert.ok(five.length > 2**2)
  for (const r of five) grid.forEach((q,i) => assert.ok(q.includes(r[i])))
}

function readable(t, grid) {
  if (t.leaf !== undefined) return t.leaf
  return {query:grid[t.q], byAnswer:t.branches.map(b => readable(b,grid))}
}

const results = []
for (let u=0; u<=3; u++) {
  const grid = points(u), rows = saturate(u,grid)
  if (u === 2) twoParameterCheck(rows,grid)
  for (const bound of [2,Infinity]) {
    const allowed = grid.map((_,q) => q).filter(q => grid[q].every(x => x <= bound))
    const {tree,depth} = solve(rows,allowed)
    assert.equal(validate(rows,tree,allowed), depth)
    results.push([u,bound,allowed.length,rows.length,depth])
    if (process.argv.includes('--trees')) {
      console.log(JSON.stringify({u,height:String(bound),depth,tree:readable(tree,grid)}))
    }
  }
}
if (process.argv.includes('--check')) {
  assert.deepEqual(results, [
    [0,2,1,1,0], [0,Infinity,1,1,0],
    [1,2,2,2,1], [1,Infinity,2,2,1],
    [2,2,6,6,3], [2,Infinity,6,6,3],
    [3,2,20,35,6], [3,Infinity,26,35,5]
  ])
  const trials = results.reduce((n,r) => n + r[3]**3, 0)
  console.log(`Depth-zero adaptive search passed ${trials} triple replays. Minima with height at most two were 0/1/3/6 and unrestricted minima were 0/1/3/5.`)
} else console.table(results)
