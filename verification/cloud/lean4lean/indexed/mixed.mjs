// Independent, untyped weak-head machine for Direct and the dual recursor.
// No project imports, type checker or Rocq outputs. Depth is the actual
// public fuel. The round cap for recursive majors is local to this model.
import assert from 'node:assert/strict'

const cap = 16
const exhausted = Symbol('out of fuel')

// de Bruijn indices are numbers. Strings are constants (optionally with
// one level after '@'). Unary arrays bind and pairs apply.
const lam = body => [body]
const app = (fn, ...xs) => xs.reduce((f, x) => [f, x], fn)
const lambda = t => Array.isArray(t) && t.length === 1
const split = t => {
  const args = []
  while (Array.isArray(t) && t.length === 2) {
    args.unshift(t[1])
    t = t[0]
  }
  return [t, args]
}
function visit(t, action, depth = 0) {
  if (typeof t === 'number') return action(t, depth)
  if (!Array.isArray(t)) return t
  if (lambda(t)) return lam(visit(t[0], action, depth + 1))
  return [visit(t[0], action, depth), visit(t[1], action, depth)]
}
const lift = (t, n) => visit(t, (i, d) => i < d ? i : i + n)

// Collect consecutive binders from the original function before inserting
// any arguments. A lambda exposed by substitution costs another core call.
function batch(fn, args) {
  let n = 0
  while (n < args.length && lambda(fn)) {
    fn = fn[0]
    n++
  }
  const body = visit(fn, (i, d) =>
    i < d ? i : i < d + n ? lift(args[n - 1 - (i - d)], d) : i - n)
  return app(body, ...args.slice(n))
}

const rhs = {
  C: lam(lam(lam(app(1, 0)))),
  L: lam(lam(lam(1))),
  R: lam(lam(lam(0)))
}
const rules = new Map([
  ['Direct', {major:3, arity:{C:1}}],
  ['Dual',   {major:4, arity:{L:0, R:0}}]
])
const name = head => typeof head === 'string' ? head.split('@', 1)[0] : null
const definitions = new Map([['id', lam(0)], ['copy', lam(app('C', 0))], ['again', 'copy']])

function core(fuel, t, log) {
  if (fuel === 0) return exhausted
  const [head, args] = split(t)
  if (args.length === 0) return t
  if (fuel === 1) return exhausted // inspecting the unapplied head
  if (lambda(head)) return core(fuel - 1, batch(head, args), log)
  const rule = rules.get(name(head))
  if (!rule || args.length <= rule.major) return t
  log?.push(name(head))
  const value = run(cap, fuel - 1, args[rule.major], log)
  if (value === exhausted) return exhausted
  const [ctor, fields] = split(value)
  const tag = name(ctor)
  if (!Object.hasOwn(rule.arity, tag) || fields.length !== rule.arity[tag]) return t
  // Dispatch ignores index syntax and constructor levels. Execute the
  // generated equation's own lambda batch, including trailing arguments.
  const supplied = args.slice(0, rule.major - 1)
  return core(fuel - 1,
    app(rhs[tag], ...supplied, ...fields, ...args.slice(rule.major + 1)), log)
}

function run(rounds, fuel, t, log) {
  for (let r = 0; r < rounds; ++r) {
    const reduced = core(fuel, t, log)
    if (reduced === exhausted) return exhausted
    const [head, args] = split(reduced)
    if (!definitions.has(head)) return reduced
    t = app(definitions.get(head), ...args)
  }
  return exhausted
}

const C = x => app('C', x)
const direct = (minor, t, ...xs) => app('Direct@0', 'M', minor, 0, t, ...xs)
const dual = (level, l, r, index, t, ...xs) => app('Dual@' + level, 2, l, r, index, t, ...xs)
const select = b => lam(lam(lam(b ? 1 : 0)))
const id = x => app('id', x)

// Compositional predictions on generator trees. shape describes the result,
// even when the source hides it under reductions. No evaluator calls here.
const row = (src, out, shape, first, rest, rounds) =>
  ({src, out, shape, first, rest, rounds, depth:Math.max(first, rest)})
const atom = (x, shape, f) => row(x, x, shape, f, 0, 1)
const wrap = p => row(app(lam(0), p.src), p.out, p.shape, p.first + 1, p.rest, p.rounds)
const delay = p => row(id(p.src), p.out, p.shape, 2,
  Math.max(p.first + 1, p.rest), p.rounds + 1)
function fork(a, b, two) {
  // The right minor takes an extra delta round. The unary minor discards
  // the constructor field but pays a beta step. Separate tests use the field.
  const src = two
    ? dual('1', b.src, id(b.src), select(false), a.src)
    : direct(lam(lift(b.src, 1)), a.src)
  if (two ? a.shape !== 'L' && a.shape !== 'R' : a.shape !== 'C')
    return row(src, src, 'stuck', a.depth + 1, 0, 1)
  const q = a.shape === 'R' ? delay(b) : b
  return row(src, b.out, b.shape, Math.max(a.depth + 1, q.first + (two ? 2 : 3)),
    q.rest, q.rounds)
}

const layers = [[atom(0, 'neutral', 1), atom(C(0), 'C', 2),
  atom('L@1', 'L', 1), atom('R@max(1,0)', 'R', 1)]]
for (let n = 1; n <= 3; n++) {
  const next = []
  for (const p of layers[n - 1]) next.push(wrap(p), delay(p))
  for (let j = 0; j < n; j++) {
    for (const a of layers[j]) for (const b of layers[n - 1 - j])
      next.push(fork(a, b, false), fork(a, b, true))
  }
  layers.push(next)
}

const counts = {sizes:layers.map(xs => xs.length), terms:0, trials:0,
  mixed:0, stuck:0, reset:0, universePairs:0, distinctSyntax:0, unequalSamples:0}
for (const layer of layers) for (const p of layer) {
  counts.terms++
  assert.ok(p.rounds <= cap)
  const log = []
  assert.deepEqual(run(p.rounds, p.depth, p.src, log), p.out)
  if (log.includes('Direct') && log.includes('Dual')) counts.mixed++
  if (p.shape === 'stuck') counts.stuck++
  if (p.rest > p.first) counts.reset++
  for (let r = 0; r <= p.rounds + 1; r++) for (let f = 0; f <= p.depth + 1; f++) {
    assert.deepEqual(run(r, f, p.src), r >= p.rounds && f >= p.depth ? p.out : exhausted)
    counts.trials++
  }
}

// The following controls are separate from the exhaustive generator tally.
function threshold(t, result, depth, rounds, visits) {
  const log = []
  assert.deepEqual(run(rounds, depth, t, log), result)
  assert.deepEqual(log, visits)
  assert.equal(run(rounds, depth - 1, t), exhausted)
  assert.equal(run(rounds - 1, depth + 4, t), exhausted)
  assert.deepEqual(run(rounds + 1, depth + 1, t), result)
}

// Compare level syntax and a few valuations independently of raw dispatch.
// Sample agreement cannot establish universal level equivalence.
const levels = new Map([
  ['0', () => 0], ['1', () => 1], ['max(1,0)', () => 1], ['u', u => u],
  ['imax(succ(u),0)', () => 0], ['imax(succ(u),u)', u => u === 0 ? 0 : u + 1]
])
for (const [v, evalV] of levels) for (const [w, evalW] of levels) {
  counts.universePairs++
  if (v !== w) counts.distinctSyntax++
  if ([0, 1, 2, 3].some(u => evalV(u) !== evalW(u))) counts.unequalSamples++
  for (const tag of ['L', 'R']) for (const supplied of [true, false]) {
    // Includes opposite selectors at positive rank and incompatible levels.
    threshold(dual(v, 1, 0, select(supplied), tag + '@' + w),
      tag === 'L' ? 1 : 0, 3, 1, ['Dual'])
  }
}

const crossed = dual('1', 1, 0, select(false), 'L@1')
const active = app('Direct@0', 'M', lam('point'), 'bottom', C('bottom'))
const self = lam(app(0, 0))
const omega = app(self, self)
threshold(app(lam(active), crossed), 'point', 5, 1, ['Direct'])
threshold(app(lam(0), crossed), 1, 4, 1, ['Dual'])
threshold(dual('1', active, omega, omega, 'L@1'), 'point', 6, 1, ['Dual', 'Direct'])
threshold(dual('1', omega, lam(0), omega, 'R@1', crossed), 1, 6, 1, ['Dual', 'Dual'])
assert.equal(run(cap, 40, dual('1', omega, 0, select(true), 'L@1')), exhausted)

// The major uses its own round allowance. Returning a neutral value leaves
// the *original* application unchanged. Its hidden calls still require fuel.
const major = dual('1', app('again', 0), omega, select(true), 'L@1')
threshold(direct(lam(lam(1)), major, omega), 0, 5, 1, ['Direct', 'Dual'])
const blocked = dual('1', 'left', 'right', select(true), direct(lam(0), major))
threshold(blocked, blocked, 6, 1, ['Dual', 'Direct', 'Dual'])
const neutral = direct(lam(0), id(crossed))
threshold(neutral, neutral, 5, 1, ['Direct', 'Dual'])

// Unsaturated heads and constructor arity mismatches never select an arm.
const partial = app('Dual@1', 2, omega, 0, crossed)
threshold(partial, partial, 2, 1, [])
for (const invalid of [app('L@1', 0), C(0), 0]) {
  const t = dual('1', 'left', 'right', select(true), invalid)
  threshold(t, t, invalid === 0 ? 2 : 3, 1, ['Dual'])
}
for (const invalid of ['C', app('C', 0, 1), 'R@1']) {
  const t = direct(lam(0), invalid)
  threshold(t, t, Array.isArray(invalid) ? 3 : 2, 1, ['Direct'])
}

// A binder retained after substitution must not capture the returned field.
threshold(direct(lam(lam(1)), C(0)), lam(1), 4, 1, ['Direct'])
threshold(direct(lam(lam(1)), C(app('B', 0)), omega), app('B', 0), 5, 1, ['Direct'])

// Excess outer rounds cannot repair a major that hits its own cap.
let hidden = 'R@1'
for (let i = 1; i < cap; ++i) hidden = id(hidden)
threshold(dual('1', omega, 0, select(false), hidden), 0, 4, 1, ['Dual'])
assert.equal(run(2 * cap, 40, dual('1', omega, 0, select(false), id(hidden))), exhausted)
assert.equal(run(2 * cap, 40, id(hidden)), 'R@1')

if (process.argv.includes('--check')) {
  assert.deepEqual(counts, {sizes:[4, 40, 720, 16160], terms:16924, trials:321370,
    mixed:6832, stuck:15160, reset:1127, universePairs:36, distinctSyntax:30, unequalSamples:26})
  console.log('Mixed budget checks passed on 16,924 terms, 321,370 budget pairs and 36 level pairs.')
} else {
  console.log(JSON.stringify(counts, null, 2))
}
