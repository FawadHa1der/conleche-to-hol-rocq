// Independent finite tests. No LeanPort calls or declaration checker.
// Trees have one atom. Pairing two trees forms an implication.
import assert from 'node:assert/strict'
const leaf = 'B'
const tree = (a, b) => [a, b]
const key = JSON.stringify
const truth = a => a !== leaf && (!truth(a[0]) || truth(a[1]))
const types = [[leaf]]
for (let n = 1; n <= 6; n++) {
  const out = []
  for (let i = 0; i < n; i++)
    for (const a of types[i]) for (const b of types[n - 1 - i]) out.push(tree(a, b))
  types.push(out)
}

// Variables are indices. All other terms carry an explicit tag.
const lam = (a, v) => ({tag: 'lam', a, v})
const app = (l, r) => ({tag: 'app', l, r})
const id = a => lam(a, 0)
function type(t, g) {
  if (typeof t === 'number') return g[t]
  if (t.tag === 'lam') return tree(t.a, type(t.v, [t.a, ...g]))
  const f = type(t.l, g)
  assert.notEqual(f, leaf)
  assert.deepEqual(f[0], type(t.r, g))
  return f[1]
}

// Independent backward proof search. Lambda introduction for arrows,
// then try a local variable with an argument for each of its domains.
// A repeated sequent on the current branch cannot improve a shortest proof.
function solve(g, a, seen = new Set()) {
  const goal = key([[...new Set(g.map(t => key(t)))].sort(), a])
  if (seen.has(goal)) return null
  const branch = new Set(seen).add(goal)
  if (a !== leaf) {
    const y = solve([a[0], ...g], a[1], branch)
    return y === null ? null : lam(a[0], y)
  }
  candidate: for (let i = 0; i < g.length; ++i) {
    let x = i
    for (let f = g[i]; f !== leaf; f = f[1]) {
      const y = solve(g, f[0], branch)
      if (y === null) continue candidate
      x = app(x, y)
    }
    return x
  }
  return null
}
function map(t, f, n = 0) {
  if (typeof t === 'number') return f(t, n)
  if (t.tag === 'lam') return lam(t.a, map(t.v, f, n + 1))
  return app(map(t.l, f, n), map(t.r, f, n))
}
function plug(t, args) {
  return map(t, (x, n) => {
    if (x < n) return x
    if (x >= n + args.length) return x - args.length
    return map(args[x - n], (i, d) => i < d ? i : i + n)
  })
}
function peel(t) {
  const args = []
  while (t.tag === 'app') {
    args.unshift(t.r)
    t = t.l
  }
  return [t, args]
}
const picture = t => typeof t === 'number' ? 'pass' : t.tag === 'lam' ? 'pause' : 'unknown'
function run(t, guarded = false, limit = Infinity) {
  let ordinary = 0, batches = 0
  for (;;) {
    let [h, args] = peel(t)
    if (h.tag !== 'lam' || !args.length)
      return {ordinary, batches, cost: batches + (args.length ? 2 : 1), t}
    if (batches === limit) return null
    const used = []
    while (h.tag === 'lam' && args.length) {
      used.unshift(args.shift())
      h = h.v
    }
    if (guarded && args.length && h === used.length)
      return {ordinary, batches, cost: batches + 3, t}
    ordinary += used.length
    ++batches
    t = args.reduce(app, plug(h, used))
  }
}
// Contract just the leftmost redex. Do not collect a batch or
// consult the guard. Only run this to completion on terminating cases.
function singleStep(t) {
  if (t.tag !== 'app') return null
  if (t.l.tag === 'lam') return plug(t.l.v, [t.r])
  const fn = singleStep(t.l)
  return fn === null ? null : app(fn, t.r)
}
function checkTrace(t, result) {
  for (let n = 0; n < result.ordinary; ++n) {
    t = singleStep(t)
    assert.notEqual(t, null)
  }
  assert.equal(singleStep(t), null)
  assert.deepEqual(t, result.t)
}
function checkOpen(t) {
  const normal = run(t), early = run(t, true)
  checkTrace(t, normal)
  assert.equal(early.cost, normal.cost)
  assert.equal(picture(early.t), picture(normal.t))
  totals[picture(early.t)]++
  totals['fee' + (early.cost - early.batches)]++
  return normal
}
const totals = {types: 0, inhabited: 0, applicable: 0, pass: 0, pause: 0, unknown: 0,
  fee1: 0, fee2: 0, fee3: 0}
for (const a of types.flat()) {
  ++totals.types
  const witness = solve([], a)
  assert.equal(witness !== null, truth(a))
  if (witness !== null) {
    ++totals.inhabited
    assert.deepEqual(type(witness, []), a)
  }
  checkOpen(0)
  checkOpen(id(a))
  if (a === leaf) continue
  const x = solve([a], a[0])
  assert.equal(x !== null, truth(a[0]))
  if (x === null) continue
  ++totals.applicable
  const direct = app(0, x)
  const skipped = app(app(lam(a[0], 1), x), x)
  for (let t of [direct, skipped]) {
    for (let k = 0; k < 5; k++) {
      assert.deepEqual(type(t, [a]), a[1])
      assert.deepEqual(checkOpen(t).t, direct)
      t = app(id(a[1]), t)
    }
  }
}

// Identity and a loop alone misclassify this application as reflecting.
// A lambda returning that loop exposes the failure. Exhaustion below
// is a bounded result, never used as a divergence certificate.
const self = lam(leaf, app(0, 0)), omega = app(self, self)
const delayed = lam(leaf, omega)
const apply = app(0, id(leaf))
assert.deepEqual(type(apply, [tree(tree(leaf, leaf), tree(leaf, leaf))]), tree(leaf, leaf))
assert.deepEqual(run(plug(apply, [id(leaf)])).t, id(leaf))
assert.equal(run(plug(apply, [omega]), false, 40), null)
assert.ok(run(delayed))
assert.equal(run(plug(apply, [delayed]), false, 40), null)

// The same replacement occurs in the arguments. The added lambdas
// must ignore all of them before the closed program is exposed.
for (let n = 0; n <= 8; n++) {
  let v = 0, p = id(leaf)
  for (let i = 0; i < n; i++) {
    v = app(v, app(0, 0))
    p = lam(leaf, p)
  }
  assert.deepEqual(run(plug(v, [p])).t, id(leaf))
}
const b = tree(leaf, leaf)
const twice = lam(tree(b, b), lam(b, app(1, app(1, 0))))
let power = id(b)
for (let n = 0; n <= 12; n++) {
  const t = app(power, id(leaf))
  assert.deepEqual(type(t, []), b)
  const result = run(t)
  checkTrace(t, result)
  assert.deepEqual(result.t, id(leaf))
  assert.equal(result.ordinary, 3 * 2 ** n - 2)
  assert.equal(result.batches, 2 ** (n + 1) - 1)
  assert.equal(result.cost, 2 ** (n + 1))
  power = app(twice, power)
}
// Next conjecture to avoid. Composing two non-reflecting sites can
// restore the input. C[f] = f I, D[x] = lambda y. x, with y : b.
// Only the inlined local expressions are tested here.
const c = app(0, id(leaf))
const d = lam(b, 1)
assert.deepEqual(type(d, [b]), tree(b, b))
assert.deepEqual(type(c, [tree(b, b)]), b)
assert.equal(run(plug(c, [delayed]), false, 40), null)
assert.ok(run(plug(d, [omega])))
const composed = plug(c, [d])
assert.deepEqual(type(composed, [b]), b)
assert.equal(run(composed).t, 0)
const fixed = lam(b, id(leaf))
assert.deepEqual(type(fixed, [b]), tree(b, b))
assert.deepEqual(run(plug(c, [fixed])).t, id(leaf))
assert.ok(run(plug(composed, [delayed])))
assert.equal(run(plug(composed, [omega]), false, 40), null)

console.log({...totals, doublingHeights: 13, repeatedVariableWidths: 9})
