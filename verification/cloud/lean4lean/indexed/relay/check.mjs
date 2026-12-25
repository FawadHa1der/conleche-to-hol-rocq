// Finite syntax experiments. No LeanPort types, preflight or declarations.
// Variables use de Bruijn indices. Arrays of length one are lambdas.
// A second evaluator keeps closures, avoiding substitution during execution.
import assert from 'node:assert/strict'
const lam = body => [body]
const app = (f, x) => [f, x]
const variable = t => typeof t === 'number'
const lambda = t => !variable(t) && t.length === 1
const application = t => !variable(t) && t.length === 2
const id = lam(0)
const self = lam(app(0, 0))
const omega = app(self, self)

function walk(t, varAt, d = 0) {
  if (variable(t)) return varAt(t, d)
  return lambda(t) ? lam(walk(t[0], varAt, d + 1)) :
    app(walk(t[0], varAt, d), walk(t[1], varAt, d))
}
function subst(t, vs) {
  return walk(t, (i, d) => {
    if (i < d) return i
    if (i - d >= vs.length) return i - vs.length
    return walk(vs[i - d], (j, k) => j < k ? j : j + d)
  })
}
function batch(t) {
  const args = []
  while (application(t)) {
    args.push(t[1])
    t = t[0]
  }
  const vs = []
  while (args.length && lambda(t)) {
    vs.unshift(args.pop())
    t = t[0]
  }
  const allowed = !args.length || t !== vs.length
  return { allowed, redex: vs.length > 0, extra: args.length,
    next: args.reverse().reduce(app, subst(t, vs)) }
}
function probe(t, budget) {
  let used = 0
  while (!lambda(t)) {
    if (used === budget) return null
    const {allowed, redex, next} = batch(t)
    if (!allowed || !redex) return null
    t = next
    used++
  }
  return {used, value: t}
}

// Variables refer to closed closures. Readback under a binder preserves
// the newly bound variables and inserts the stored closed terms directly.
function read({t, env}, d = 0) {
  if (variable(t)) return t < d ? t : read(env[t - d])
  return lambda(t) ? lam(read({t: t[0], env}, d + 1)) :
    t.map(s => read({t: s, env}, d))
}
function execute(t, fuel, delayOlder = false) {
  let env = [], used = 0
  const stack = []
  while (used < fuel) {
    while (variable(t) || application(t)) {
      if (variable(t)) {
        const binding = env[t]
        t = binding.t
        env = binding.env
      } else {
        stack.push({t: t[1], env})
        t = t[0]
      }
    }
    if (!stack.length) return {used, value: read({t, env})}
    // A binding created in this batch is invisible until it ends.
    // An older one was substituted before this batch began. Following
    // an older closure cannot expose a binding created in this batch.
    let fresh = 0
    while (stack.length) {
      if (lambda(t)) {
        env = [stack.pop(), ...env]
        t = t[0]
        fresh++
      } else if (!delayOlder && variable(t) && t >= fresh) {
        const binding = env[t]
        t = binding.t
        env = binding.env
        fresh = 0
      } else break
    }
    used++
  }
  return null
}

for (let h = 0; h <= 48; ++h) {
  let t = id
  for (let i = 0; i < h; ++i) t = app(id, t)
  assert.deepEqual(probe(t, h), {used: h, value: id})
  assert.deepEqual(execute(t, h + 1), probe(t, h))
  assert.equal(execute(t, h), null)
  assert.equal(probe(omega, h), null)
  assert.equal(execute(omega, h + 1), null)
}
const risky = app(app(lam(1), id), id)
assert.equal(batch(risky).allowed, false)
assert.deepEqual(execute(subst(risky, [id]), 2), {used: 1, value: id})
assert.equal(execute(subst(batch(risky).next, [id]), 1), null)

// Delaying all variables overcharges this case by one. The variable
// at index one under the innermost lambda refers to an older batch.
const older = app(app(lam(app(app(lam(1), 0), 0)), id), id)
assert.deepEqual(probe(older, 3), {used: 3, value: id})
assert.deepEqual(execute(older, 4), probe(older, 3))
assert.equal(execute(older, 4, true), null)
assert.deepEqual(execute(older, 5, true), {used: 4, value: id})

const initialSeed = 0x524c4159
let seed = initialSeed
function choice(n) {
  seed = (Math.imul(1664525, seed) + 1013904223) >>> 0
  return Math.floor(n * seed / 2 ** 32)
}
function term(nodes, depth) {
  if (nodes <= 1) return depth ? choice(depth) : id
  const op = choice(5)
  if (depth && !op) return choice(depth)
  if (op < 3) return lam(term(nodes - 1, depth + 1))
  const left = 1 + choice(nodes - 1)
  return app(term(left, depth), term(nodes - left, depth))
}
let safe = 0, rejected = 0, paused = 0, exhausted = 0
const samples = 24000
for (let i = 0; i < samples; ++i) {
  const p = app(term(8, 0), term(6, 0))
  const k = choice(6)
  const result = probe(p, k)
  assert.deepEqual(result, execute(p, k + 1))
  if (result) paused++
  else exhausted++

  // Open spine with one outer parameter. If denied, close it with
  // the constant function that absorbs all the leftover arguments.
  const xs = Array.from({length: 1 + choice(5)}, () => term(4, 1))
  const body = xs.reduce(app, lam(term(6, 2)))
  const {allowed, extra, next} = batch(body)
  if (allowed) {
    const x = term(7, 0)
    assert.deepEqual(batch(subst(body, [x])).next, subst(next, [x]))
    safe++
  } else {
    let x = id
    for (let j = 0; j < extra; ++j) x = lam(x)
    assert.deepEqual(execute(subst(body, [x]), 2), {used: 1, value: id})
    assert.equal(execute(subst(next, [x]), 1), null)
    rejected++
  }
}
assert.ok(safe && rejected && paused && exhausted)
console.log({initialSeed, samples, paused, exhausted, safe, rejected, heights: 49})
