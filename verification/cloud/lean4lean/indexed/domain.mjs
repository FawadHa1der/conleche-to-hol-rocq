// Small independent fuel model for the dependent domain trees. No
// LeanPort checker, term inference, Rocq input or kernel evidence.
// Compare a recursive budgeted run with a flat minimum-cost formula.
import assert from 'node:assert/strict'

const trial = (id, m, c, k, j, ok) => ({id, m, c, k, j, ok})
const cases = [
  trial('A', 0, 0, 0, 0, true),   // easy
  trial('B', 0, 1, 0, 0, false),  // crossed
  trial('C', 0, 3, 1, 5, true),   // internal beta stack
  trial('D', 0, 2, 8, 0, true),   // wide right spine
  trial('E', 10, 1, 0, 0, true),  // outer beta stack
  trial('F', 1, 0, 2, 7, false)  // crossed after internal delays
]

// An array is a binary fork. The level model uses null for zero,
// 1 for its successor and {left,right} for imax.
const imax = (left, right) => ({left, right})
function universe(t) {
  if (Array.isArray(t)) return imax(universe(t[0]), universe(t[1]))
  let u = null
  for (let i = 0; i < t.k; i++) u = imax(1, u)
  return imax(null, imax(null, u))
}
function guard(u, f) {
  // In this fragment each imax strips one layer until a zero
  // suppresses its left operand. No positive right endpoints.
  while (u !== null) {
    if (f === 0) return false
    f--
    u = u.right
  }
  return true
}

const low = 'decline', no = 'reject', yes = 'accept'
function compare(t, f) {
  if (f <= 0) return low
  if (Array.isArray(t)) {
    const domain = compare(t[0], f-1)
    return domain === yes ? compare(t[1], f-1) : domain
  }
  // P -> A consumes one binder. Trial gates use the existing
  // delayed family's costs. Model no other declaration shapes.
  f--
  if (f < t.k+3 || f < t.m+3) return low
  if (t.ok && !t.c && !t.j) return yes
  f -= t.k
  if (f < t.j + (t.c ? 3 : 4)) return low
  if (!t.ok) return f >= 7 ? no : low
  return f >= 4 && f >= 2+t.c ? yes : low
}

// Independently flatten the tree and take the maximum of demands
// along the visited prefix, including the first crossed trial.
function flatten(t, d, out) {
  if (!Array.isArray(t)) return out.push({d, a:t})
  flatten(t[0], d+1, out)
  flatten(t[1], d+1, out)
}
function cost({m,c,k,j,ok}) {
  const easy = ok && !c && !j
  const header = easy ? Math.max(2,k+1)
    : k + Math.max(ok ? Math.max(4,2+c) : 7, j + (c ? 3 : 4))
  return Math.max(3+Math.max(k,m), header)
}

const stats = {trees:0, fuels:0, accepted:0, crossed:0, skipped:0, guardRaised:0,
  repeatedSignatures:0, variablePrefixes:0}
const signatures = new Map(), prefixes = new Map()
function check(t) {
  const u = imax(1, universe(t)), xs = []
  flatten(t, 0, xs)
  const last = xs.at(-1), gate = 3 + last.d + last.a.k
  let need = 0, verdict = yes, prefix = ''
  for (const x of xs) {
    prefix += x.d + x.a.id
    need = Math.max(need, x.d + 2 + cost(x.a))
    if (!x.a.ok) {
      verdict = no
      if (x !== last) stats.skipped++
      break
    }
  }
  const threshold = Math.max(need, gate)
  stats.trees++
  if (verdict === yes) stats.accepted++
  else stats.crossed++
  if (gate > need) stats.guardRaised++

  // Exercise every fuel through one above the largest possible
  // comparison or guard cost on the enumerated tree.
  const cap = Math.max(gate, ...xs.map(({d,a}) => d+2+cost(a))) + 1
  let first = -1
  for (let f = 0; f <= cap; f++) {
    const c = compare(t, f-1) // outer forall P
    const answer = guard(u, f) ? c : low
    assert.equal(c, f < need ? low : verdict)
    assert.equal(answer, f < threshold ? low : verdict)
    if (first === -1 && answer !== low) first = f
    stats.fuels++
  }
  assert.equal(first, threshold)
  if (verdict === yes) return
  const key = prefix + '/' + gate
  if (signatures.has(key)) {
    assert.equal(first, signatures.get(key))
    stats.repeatedSignatures++
  }
  signatures.set(key, first)
  if (!prefixes.has(prefix)) prefixes.set(prefix, new Set())
  prefixes.get(prefix).add(first)
}

const trees = [[], cases]
for (let n = 1; n <= 5; n++) {
  if (n > 1) {
    trees[n] = []
    for (let i = 1; i < n; i++) {
      for (const l of trees[i]) for (const r of trees[n-i]) trees[n].push([l,r])
    }
  }
  for (const t of trees[n]) check(t)
}
stats.variablePrefixes = [...prefixes.values()].filter(s => s.size > 1).length
// The paired rejection controls separate an arbitrarily large
// skipped delay from an equally large increase in the guard.
for (const k of [0,1,8,63,512]) {
  const deep = ok => trial('deep', 4+k, 1, 0, 0, ok)
  const wide = trial('wide', 0, 1, 6+k, 0, true)
  const left = trial('left', 0, 1, 0, 0, true)
  const crossed = cases[1]
  const run = (t, f) => guard(imax(1, universe(t)), f) ? compare(t, f-1) : low
  assert.equal(run([left,deep(false)], 9+k), low)
  assert.equal(run([left,deep(false)], 10+k), no)
  assert.equal(run([left,deep(true)], 10+k), yes)
  assert.equal(run([crossed,deep(true)], 10), no)
  assert.equal(compare([crossed,wide], 9), no)
  assert.equal(run([crossed,wide], 9+k), low)
  assert.equal(run([crossed,wide], 10+k), no)
}

if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {trees:115818, fuels:2300079, accepted:15764, crossed:100054,
    skipped:92172, guardRaised:3173, repeatedSignatures:82436, variablePrefixes:57})
  console.log('Domain fuel model passed 2,300,079 comparisons on 115,818 trees. ' +
    'The universe guard raised 3,173 thresholds. All 82,436 repeated suffix signatures agreed.')
} else console.log(JSON.stringify(stats, null, 2))
