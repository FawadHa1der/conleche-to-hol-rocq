// Independent finite model with plain programs at the tips. The source
// steps one beta at a time. The second evaluator batches lambdas and
// substitutes labels as inert constants before evaluating anything.
import assert from 'node:assert/strict'

const lam = (body, label = 0) => ({kind: 'lam', label, body})
const app = (fn, arg) => ({kind: 'app', fn, arg})
const tip = body => ({kind: 'tip', body})
const ask = (guard, l, r) => ({kind: 'ask', guard, l, r})
const isVar = Number.isInteger
const id = lam(0)
const dup = lam(app(0, 0), [0, 1])
const omega = app(dup, dup)
const church = bit => app(app(lam(lam(bit ? 1 : 0, [0, 1])), 0), 1)
const delay = (n, x) => n ? app(id, delay(n - 1, x)) : x
const lift = (x, d = 0) => typeof x === 'string' ? x : isVar(x) ? x + (x >= d) :
  x.kind === 'lam' ? lam(lift(x.body, d + 1), x.label) : app(lift(x.fn, d), lift(x.arg, d))
function sub(x, value, d = 0) {
  if (typeof x === 'string') return x
  if (isVar(x)) return x === d ? value : x - (x > d)
  if (x.kind === 'lam') return lam(sub(x.body, lift(value), d + 1), x.label)
  return app(sub(x.fn, value, d), sub(x.arg, value, d))
}
function source(t) {
  const seen = new Set()
  let batches = 0, beta = 0, remaining = 0
  while (true) {
    const key = JSON.stringify(t)
    if (seen.has(key)) return null // exact deterministic cycle
    assert(beta < 200, 'unclassified run')
    seen.add(key)
    const stack = []
    let f = t
    while (f.kind === 'app') { stack.push(f.arg); f = f.fn }
    if (!stack.length || isVar(f) || typeof f === 'string') {
      return {out: t, beta, cost: batches + (stack.length ? 2 : 1)}
    }
    if (!remaining) {
      batches++
      for (let g = f; g.kind === 'lam' && remaining < stack.length; g = g.body) remaining++
    }
    beta++
    remaining--
    t = stack.reverse().reduce((g, a, i) => i ? app(g, a) : sub(g.body, a), f)
  }
}
function paint(x, depth = 0) {
  if (isVar(x)) return x < depth ? x : x === depth ? 'L' : 'R'
  if (x.kind === 'lam') return lam(paint(x.body, depth + 1), x.label)
  return app(paint(x.fn, depth), paint(x.arg, depth))
}
function emit(d) {
  return d.kind === 'tip' ? d.body : ask(paint(d.guard), emit(d.l), emit(d.r))
}
// Arguments here have no free indices. Both open guard slots have
// become constants, so insertion beneath binders needs no shift.
function instantiate(x, args, depth = 0) {
  if (isVar(x)) return x < depth ? x : args[x - depth] ?? (x - args.length)
  if (x.kind === 'lam') return lam(instantiate(x.body, args, depth + 1), x.label)
  if (x.kind === 'app') return app(instantiate(x.fn, args, depth), instantiate(x.arg, args, depth))
  return x
}
function machine(x, fuel, active = false) {
  if (fuel <= 0) return null
  if (x.kind === 'ask') {
    const z = machine(x.guard, fuel - 1)
    if (z === null) return null
    if (z !== 'L' && z !== 'R') return active ? ask(z, x.l, x.r) : x
    return machine(z === 'L' ? x.l : x.r, fuel - 2, active)
  }
  if (x.kind !== 'app') return x
  if (fuel === 1) return null
  const args = [], values = []
  let g = x
  while (g.kind === 'app') { args.unshift(g.arg); g = g.fn }
  if (g.kind !== 'lam') return x
  while (args.length && g.kind === 'lam') {
    values.unshift(args.shift())
    g = g.body
  }
  return machine(args.reduce(app, instantiate(g, values)), fuel - 1, active)
}
function predict(d) {
  if (d.kind === 'tip') {
    const a = source(d.body)
    return a && {...a, active: a.out}
  }
  const a = source(d.guard)
  if (!a) return null
  if (!isVar(a.out)) return {cost: a.cost + 1, out: emit(d), active: emit({...d, guard: a.out})}
  const branch = predict(a.out === 0 ? d.l : d.r)
  return branch && {...branch, cost: 2 + Math.max(a.cost - 1, branch.cost)}
}
function *terms(n, depth = 2) {
  if (n === 1) { for (let i = 0; i < depth; i++) yield i; return }
  for (const body of terms(n - 1, depth + 1)) yield lam(body, [n, depth])
  for (let k = 1; k < n - 1; k++)
    for (const f of terms(k, depth))
      for (const x of terms(n - 1 - k, depth)) yield app(f, x)
}
const stats = {guards: 0, trees: 0, fuelCases: 0, cycles: 0, repairs: 0, hits: 0, misses: 0}
function check(d) {
  const a = predict(d), e = emit(d)
  stats.trees++
  if (!a) stats.cycles++
  if (a && JSON.stringify(a.out) !== JSON.stringify(a.active)) stats.repairs++
  for (let f = 0; f <= (a ? a.cost + 1 : 14); f++) {
    const ok = a && f >= a.cost
    assert.deepEqual(machine(e, f), ok ? a.out : null)
    assert.deepEqual(machine(e, f, true), ok ? a.active : null)
    stats.fuelCases++
  }
}
const bad = tip(omega), good = tip(id)
const nested = ask(delay(3, church(false)), bad, tip(app(lam(id), omega)))
for (let n = 1; n <= 9; n++) for (const t of terms(n)) {
  stats.guards++
  const a = source(t)
  if (a) {
    assert.deepEqual(machine(paint(t), a.cost), paint(a.out))
    assert.equal(machine(paint(t), a.cost - 1), null)
    stats[isVar(a.out) ? 'hits' : 'misses']++
  }
  check(ask(t, good, bad))
  check(ask(t, bad, nested))
  check(ask(church(true), ask(t, bad, bad), nested))
}
for (const b of [true, false]) for (let n = 0; n <= 16; n++) {
  const d = ask(delay(n, church(b)), b ? good : bad, b ? bad : good)
  assert.equal(predict(d).cost, n + 3)
  check(d)
}
check(ask(omega, good, good))
check(ask(app(0, omega), bad, bad))
check(ask(app(id, id), bad, bad))
if (process.argv.includes("--check")) assert.deepEqual(stats, {
  guards: 28544, trees: 85669, fuelCases: 475602, cycles: 2844,
  repairs: 15757, hits: 1420, misses: 27123
})
console.log(stats)

// Synchronized calls. P,Q stand for already-normal index selectors.
// This simple type model only covers the two Church programs here.
// It has no Lean conversion, proof irrelevance or context transport.
const typeOf = {L: 'BL', R: 'BR', P: 'T', Q: 'T'}
function infer(x, env = []) {
  if (isVar(x)) return env[x]
  if (x.kind === 'lam') {
    const body = infer(x.body, [x.label, ...env])
    return body && [x.label, body]
  }
  if (x.kind === 'app') {
    const a = infer(x.fn, env)
    return Array.isArray(a) && a[0] === infer(x.arg, env) ? a[1] : null
  }
  return typeOf[x]
}
function ballot(n, bit, asIndex) {
  const a = asIndex ? 'T' : 'BL', b = asIndex ? 'T' : 'BR'
  const args = asIndex ? ['P', 'Q'] : ['L', 'R']
  let x = args.reduce(app, lam(lam(bit ? 1 : 0, b), a))
  while (n-- > 0) x = app(lam(0, bit ? a : b), x)
  return x
}
function compatible(i, t) {
  if (infer(i) !== 'T') return false
  const fibre = {P: 'BL', Q: 'BR'}[source(i).out]
  return fibre === infer(t)
}
const armL = lam(0, 'bottom'), armR = lam(app(armL, 0), 'bottom')
assert.notDeepEqual(armL, armR)
assert.deepEqual(infer(armL), infer(armR))
const sync = {pairs: 0, compatible: 0, fuelCases: 0, slowerIndices: 0}
for (const b of [false, true]) for (let j = 0; j <= 10; j++) {
  const t = ballot(j, b, false)
  assert.equal(source(t).out, b ? 'L' : 'R')
  for (const c of [false, true]) for (let k = 0; k <= 19; k++) {
    const i = ballot(k, c, true)
    const e = {...ask(t, armL, armR), index: i}
    const aligned = compatible(i, t)
    assert.equal(aligned, c === b)
    sync.pairs++
    sync.compatible += Number(aligned)
    const cost = source(i).cost
    assert.equal(cost, k + 2)
    if (cost > j + 3) sync.slowerIndices++
    for (let f = 0; f <= j + 4; f++) {
      const expected = f < j + 3 ? null : b ? armL : armR
      assert.deepEqual(machine(e, f), expected)
      assert.deepEqual(machine({...e, index: omega}, f), expected)
      sync.fuelCases++
    }
  }
}
// Agreement alone is insufficient. This term computes the right tag
// through an incorrectly annotated identity.
const incorrect = app(lam(0, 'BL'), 'R')
assert.equal(machine(incorrect, 2), 'R')
assert.equal(compatible(ballot(0, false, true), incorrect), false)
if (process.argv.includes("--check")) assert.deepEqual(sync, {
  pairs: 880, compatible: 440, fuelCases: 8800, slowerIndices: 572
})
console.log(sync)
