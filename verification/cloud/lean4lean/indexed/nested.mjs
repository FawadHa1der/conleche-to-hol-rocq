// Bounded experiment on a small untyped subset. Uses no prover or project files.
// Measure two-dimensional success sets by running a de Bruijn evaluator.
// Predictions below are made on the generator trees, before lambda compilation.
import assert from 'node:assert/strict'

const lam = body => ({body})
const app = (f, ...xs) => xs.reduce((fn, arg) => ({fn, arg}), f)
const spine = e => {
  const xs = []
  while (e?.fn !== undefined) {
    xs.unshift(e.arg)
    e = e.fn
  }
  return [e, ...xs]
}
const rewrite = (e, act, d = 0) => {
  if (typeof e === 'number') return act(e, d)
  if (e?.body !== undefined) return lam(rewrite(e.body, act, d+1))
  if (e?.fn !== undefined) return app(rewrite(e.fn, act, d), rewrite(e.arg, act, d))
  return e
}
const lift = (e, by) => rewrite(e, (i,d) => i < d ? i : i + by)
const subst = (body, x) => rewrite(body, (i,d) =>
  i < d ? i : i === d ? lift(x, d) : i-1)

// Contract the original head's syntactically consecutive binders in a batch.
function beta(head, args) {
  let cursor = head, body = head
  while (cursor?.body !== undefined && args.length) {
    body = subst(body.body, args.shift())
    cursor = cursor.body
  }
  return app(body, ...args)
}

const C = p => app('C', p)
const call = (minor, t, ...tail) => app('F', 'M', minor, 0, t, ...tail)
const rhs = lam(lam(lam(app(1, 0))))
const delta = new Map([['copy', lam(C(0))], ['again', 'copy'], ['id', lam(0)]])
const fail = Symbol('out of fuel')
const cap = 16  // Local cap for recursive majors in this finite experiment.

function core(f, e) {
  if (f <= 0) return fail
  if (e?.fn === undefined) return e
  const [h,...args] = spine(e)
  const head = core(f-1,h)
  if (head === fail) return fail
  if (head?.body !== undefined) return core(f-1, beta(head,args))
  if (head !== 'F' || args.length < 4) return e
  const [M,m,,t,...tail] = args
  const major = run(cap,f-1,t)
  if (major === fail) return fail
  const fields = spine(major)
  return fields[0] === 'C' && fields.length === 2
    ? core(f-1,app(rhs,M,m,fields[1],...tail)) : e
}

function run(r, f, e) {
  for (let i=0; i<r; i++) {
    const h = core(f,e)
    if (h === fail) return fail
    const [n,...args] = spine(h)
    if (!delta.has(n)) return h
    e = app(delta.get(n), ...args)
  }
  return fail
}

// Costs here are actual depths (one greater than Rocq's predecessor).
// The initial and subsequent rounds may require different depths.
const predict = (code, out, first, rest, rounds) =>
  ({code,out,first,rest,rounds,fuel:Math.max(first,rest)})
const tower = [[predict(0,0,1,0,1),predict(C(0),C(0),2,0,1),
  predict(app('again',0),C(0),2,3,3)]]
for (let n=1; n<=4; n++) {
  const row = []
  for (const a of tower[n-1]) {
    row.push(predict(app(lam(0),a.code),a.out,1+a.first,a.rest,a.rounds))
    row.push(predict(app('id',a.code),a.out,2,Math.max(1+a.first,a.rest),1+a.rounds))
  }
  for (let i=0; i<n; i++) for (const a of tower[i]) for (const b of tower[n-1-i]) {
    const e = call(lam(lift(b.code,1)),a.code)
    row.push(spine(a.out)[0] === 'C'
      ? predict(e,b.out,Math.max(1+a.fuel,3+b.first),b.rest,b.rounds)
      : predict(e,e,1+a.fuel,0,1))
  }
  tower.push(row)
}

let trials=0, ignored=0, reset=0
const terms = tower.flat()
for (const a of terms) {
  assert.ok(a.rounds <= cap)
  if (a.out === a.code && spine(a.out)[0] === 'F') ignored++
  if (a.first < a.rest) reset++
  for (let r=0; r<=a.rounds+1; r++) for (let f=0; f<=a.fuel+1; f++) {
    const expected = r>=a.rounds && f>=a.fuel ? a.out : fail
    assert.deepEqual(run(r,f,a.code), expected)
    trials++
  }
}

// Use a genuinely data-dependent field and a trailing argument.
// The outer round limit is just one, even when the major needs three.
let tree = app('again',0)
const project = lam(lam(1))
for (let n=0; n<=32; n++) {
  const e = call(project,tree,C(0))
  const at = n===0 ? 4 : 5+n
  assert.equal(run(1,at-1,e),fail)
  assert.equal(run(1,at,e),0)
  tree = call(lam(app('again',0)),tree)
}

// Changing the field alone changes the output. No typing check takes place.
const wrong = call(project,C(app('B',0)),C(0))
assert.equal(run(1,4,wrong),fail)
assert.deepEqual(run(1,5,wrong),app('B',0))
const tally = {sizes:tower.map(row=>row.length), terms:terms.length, trials, ignored, reset}
if (process.argv.includes('--check')) {
  assert.deepEqual(tally, {sizes:[3,15,120,1185,13080], terms:14403,
    trials:404671, ignored:6084, reset:1591})
  console.log('Nested budget checks passed on 14,403 terms and 404,671 depth/round combinations.')
} else {
  console.log(JSON.stringify(tally,null,2))
}
