import assert from 'node:assert/strict'

// de Bruijn indices, unary arrays for lambdas, pairs for application
const mapVars = (t, f, d = 0) => Array.isArray(t)
  ? t.map(x => mapVars(x, f, d + Number(t.length === 1))) : f(t, d)
function beta(body, arg) {
  return mapVars(body, (i, d) => i === d
    ? mapVars(arg, (j, k) => j < k ? j : j + d)
    : i < d ? i : i - 1)
}
function step(t) {
  if (!Array.isArray(t)) return
  const [f, a] = t
  if (a !== undefined && f.length === 1) return beta(f[0], a)
  const p = step(f)
  if (p !== undefined) return a === undefined ? [p] : [p, a]
  if (a !== undefined) {
    const q = step(a)
    if (q !== undefined) return [f, q]
  }
}
function normal(t) {
  for (let i = 0; i < 500; i++) {
    const u = step(t)
    if (u === undefined) return t
    t = u
  }
  throw Error('fuel exhausted')
}
const I = [0], D = [[0,0]], omega = [D,D], K = [[1]], F = [[0]]
assert.deepEqual(step(omega), omega)
assert.deepEqual(normal([[K,I],omega]), I)
assert.deepEqual(normal([[F,I],D]), D)
assert.deepEqual(step([K,0]), [1]) // avoid capture
function church(n) {
  let t = 0
  while (n--) t = [1,t]
  return [[t]]
}
for (let m = 1; m <= 6; m++)
  for (let n = 1; n <= 6; n++)
    assert.deepEqual(normal([church(m),[church(n),0]]), [church(m*n)[0][0]])

// Enumerate full binary trees by number of internal nodes.
const trees = [['B']]
for (let i = 1; i <= 7; i++) {
  trees[i] = []
  for (let j = 0; j < i; j++)
    for (const l of trees[j])
      for (const r of trees[i-j-1]) trees[i].push([l,r])
}
const valid = t => t === 'B' || (Array.isArray(t) && t.length === 2 && t.every(valid))
// Bidirectional checking with all binders B and optional tree conversion.
function check(t, goal, collapse, depth = 0) {
  if (!valid(goal)) return false
  if (!Array.isArray(t)) return t >= 0 && t < depth && (collapse || goal === 'B')
  if (t.length === 1) return collapse ? check(t[0], 'B', true, depth+1)
    : goal[0] === 'B' && Array.isArray(goal) && check(t[0], goal[1], false, depth+1)
  return check(t[0], ['B',goal], collapse, depth) && check(t[1], 'B', collapse, depth)
}
assert(!check(D, ['B','B'], false))
assert(check(I, ['B','B'], false))
assert(!check([1], 'B', true))
assert.equal(trees.flat().length, 626)
for (const goal of trees.flat())
  for (const t of [I,D,omega,K,F,[I,I]]) assert(check(t,goal,true))
console.log('626 trees × 6 terms, 36 products and reduction controls passed')
