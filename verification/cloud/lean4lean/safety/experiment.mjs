// Independent finite tests of Observe.v, Guard.v, Stuck.v and Compatible.v. Run with Node 24.
// All target lambdas have the same closed annotation. Weak-head evaluation
// ignores that annotation, so the only extra syntax we need is the atom Prop.
import assert from 'node:assert/strict'

const fuel = 48
const maxNodes = 8192
const maxDepth = 512
const limit = Symbol('term limit')

// Prefix codes with delimited indices distinguish trees exactly. Compare
// whole states for cycles. Cap the expanded size even when subtrees share.
function node(k, a, b, nodes, depth, key, free) {
  if (nodes > maxNodes || depth > maxDepth) throw limit
  return { k, a, b, nodes, depth, key, free }
}
const V = i => node('var', i, null, 1, 1, i + ';', i + 1)
const L = b => node('lam', b, null, 1 + b.nodes, 1 + b.depth,
  'L' + b.key, Math.max(0, b.free - 1))
const A = (f, x) => node('app', f, x, 1 + f.nodes + x.nodes,
  1 + Math.max(f.depth, x.depth), '@' + f.key + x.key, Math.max(f.free, x.free))
const prop = node('sort', null, null, 1, 1, 'P', 0)
const I = L(V(0))
const dup = L(A(V(0), V(0)))
const omega = A(dup, dup)
const trigger = A(dup, prop)
const stuck = A(prop, prop)

// Krivine machine on direct source terms. No rewriting, continuations
// from the translation, or source-level substitution are used here.
function direct(term) {
  let env = []
  const args = []
  let steps = 0
  for (;;) {
    if (term.k === 'var') {
      const binding = env[term.a]
      term = binding[0]
      env = binding[1]
    } else if (term.k === 'app') {
      args.push([term.b, env])
      term = term.a
    } else {
      assert.equal(term.k, 'lam')
      if (!args.length) return steps
      if (steps === fuel) return null
      env = [args.pop(), ...env]
      term = term.a
      steps++
    }
  }
}

// Independent syntactic weak-head reducer. Every contracted argument is
// closed, so inserting it under a binder requires no shifts.
function subst(body, arg, d = 0) {
  if (body.free <= d) return body
  switch (body.k) {
    case 'var':
      assert.equal(body.a, d)
      return arg
    case 'lam': return L(subst(body.a, arg, d + 1))
    case 'app': return A(subst(body.a, arg, d), subst(body.b, arg, d))
  }
}
function step(t) {
  if (t.k !== 'app') return null
  if (t.a.k === 'lam') {
    assert.equal(t.b.free, 0)
    return subst(t.a.a, t.b)
  }
  const f = step(t.a)
  return f && A(f, t.b)
}

function run(t, budget) {
  const seen = new Set()
  try {
    for (let n = 0; ; n++) {
      assert.equal(t.free, 0)
      if (seen.has(t.key)) return { status: 'cycle' }
      seen.add(t.key)
      const u = step(t)
      if (!u) return { status: 'halt', n, t }
      if (n === budget) return { status: 'inconclusive' }
      t = u
    }
  } catch (e) {
    if (e !== limit) throw e
    return { status: 'inconclusive' }
  }
}

const ret = L(L(A(V(0), V(1))))
const enter = L(L(L(A(V(2), L(A(A(V(0), V(2)), V(1)))))))
const stop = L(I)
function cps(t) {
  switch (t.k) {
    case 'var': return t
    case 'lam': return A(ret, L(cps(t.a)))
    case 'app': return A(A(enter, cps(t.a)), cps(t.b))
  }
}
function observe(t, k = stop) {
  if (t.k === 'lam') return A(k, L(cps(t.a)))
  assert.equal(t.k, 'app')
  return observe(t.a, L(A(A(V(0), cps(t.b)), k)))
}

function compare(t) {
  assert.equal(t.free, 0)
  const source = run(t, fuel)
  const n = direct(t)
  if (source.status === 'halt') assert.equal(source.n, n)
  if (source.status === 'cycle') assert.equal(n, null)
  const obs = observe(t)
  const watched = run(obs, 7 * fuel + 1)
  const instrumented = run(A(obs, trigger), 7 * fuel + 3)
  // Compatible.v supplies two inert arguments. Only weak-head costs
  // are tested here, regardless of other permitted reduction orders.
  const checked = run(A(A(obs, prop), prop), 7 * fuel + 2)
  if (checked.status === 'halt') assert.equal(checked.t.key, stuck.key)
  if (watched.status === 'halt') assert.equal(watched.t.key, I.key)
  if (instrumented.status === 'halt') assert.equal(instrumented.t.key, stuck.key)
  const statuses = [source, watched, instrumented, checked].map(r => r.status)
  assert(!(statuses.includes('cycle') && statuses.includes('halt')), t.key)
  if (n !== null) assert(!statuses.includes('cycle'), t.key)
  if (statuses.includes('inconclusive')) return 'inconclusive'
  if (n === null) return 'cycle'
  let spine = 0
  for (let f = t; f.k === 'app'; f = f.a) spine++
  assert.equal(watched.n, 7 * n + 1 - 3 * spine)
  assert.equal(instrumented.n, 7 * n + 3 - 3 * spine)
  assert.equal(checked.n, 7 * n + 2 - 3 * spine)
  return 'halt'
}

assert.equal(step(trigger).key, stuck.key)
assert.equal(step(stuck), null)
const K = L(L(V(1)))
const grow = L(A(A(V(0), V(0)), V(0)))
for (const t of [I, K, L(omega), A(I, I), A(A(K, I), omega), A(dup, I)])
  assert.equal(compare(t), 'halt')
for (const t of [omega, A(I, omega), A(omega, I)])
  assert.equal(compare(t), 'cycle')
// The stack grows without repeating these states. Fuel exhaustion alone
// cannot establish divergence, including when the input actually diverges.
assert.equal(compare(A(grow, grow)), 'inconclusive')

// Enumerate every closed term through size 11, one node per variable,
// application or lambda. Indices are zero-based and count nearest first.
function* terms(size, depth = 0) {
  if (size === 1) {
    for (let i = 0; i < depth; i++) yield V(i)
    return
  }
  for (const b of terms(size - 1, depth + 1)) yield L(b)
  for (let i = 1; i < size - 1; i++)
    for (const f of terms(i, depth))
      for (const x of terms(size - i - 1, depth)) yield A(f, x)
}
const counts = { halt: 0, cycle: 0, inconclusive: 0 }
for (let size = 1; size <= 11; size++)
  for (const t of terms(size)) counts[compare(t)]++
const total = Object.values(counts).reduce((a, b) => a + b)
assert.equal(total, 41272)
console.log({ total, ...counts, fuel, maxNodes, maxDepth })
console.log('10 fixtures passed. Cutoffs are inconclusive. Raw evaluation only.')
