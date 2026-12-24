// Two independent untyped strategies. Numbers are de Bruijn indices,
// strings name constants with optional level syntax after @. No checker,
// declaration admission, typing derivation or Rocq input.
import assert from 'node:assert/strict'
const lam = body => ({body})
const app = (f,...xs) => xs.reduce((fn,arg) => ({fn,arg}),f)
const isApp = e => typeof e === 'object' && 'arg' in e
const isLam = e => typeof e === 'object' && 'body' in e
const name = e => typeof e === 'string' ? e.split('@')[0] : null
const direct = (minor,major,...xs) => app('Direct@0','M',minor,0,major,...xs)
const dual = (l,r,major,...xs) => app('Dual@1','N',l,r,'Q',major,...xs)
const field = x => app('C',x)
const left = 'L@max(1,0)', right = 'R@0'
const self = lam(app(0,0)), omega = app(self,self)
const bodies = new Map([
  ['id',lam(0)], ['make',lam(field(0))], ['copy','make'],
  ['alias','Dual@1'], ['first',left], ['end','first']
])

// One active step, one binder at a time. Each event carries its path
// under applications (f = function, m = demanded major).
function shift(e,n,k = 0) {
  if (isApp(e)) return app(shift(e.fn,n,k),shift(e.arg,n,k))
  if (isLam(e)) return lam(shift(e.body,n,k+1))
  return Number.isInteger(e) && e >= k ? e+n : e
}
function subst(e,x,k = 0) {
  if (isApp(e)) return app(subst(e.fn,x,k),subst(e.arg,x,k))
  if (isLam(e)) return lam(subst(e.body,x,k+1))
  if (!Number.isInteger(e) || e < k) return e
  return e === k ? shift(x,k) : e-1
}
function step(e,p = '') {
  if (bodies.has(e)) return [bodies.get(e),p+'delta:'+e]
  if (!isApp(e)) return
  const {fn:f,arg:a} = e
  if (isLam(f)) return [subst(f.body,a),p+'beta']
  const head = step(f,p+'f')
  if (head) return [app(head[0],a),head[1]]
  if (!isApp(f) || !isApp(f.fn) || !isApp(f.fn.fn)) return
  const op = f.fn.fn.fn
  if (name(op) === 'Direct') {
    if (isApp(a) && a.fn === 'C') return [app(f.fn.arg,a.arg),p+'C']
  } else if (isApp(op) && name(op.fn) === 'Dual') {
    if (name(a) === 'L') return [f.fn.fn.arg,p+'L']
    if (name(a) === 'R') return [f.fn.arg,p+'R']
  } else return
  const major = step(a,p+'m')
  if (major) return [app(f,major[0]),major[1]]
}

// Public model: original-head batching and recursive inspection of majors.
// Record every computational event including work on a missed major.
// The generated RHS lambda batch costs depth but is internal to iota.
function split(e) {
  const xs = []
  while (isApp(e)) { xs.push(e.arg); e = e.fn }
  return [e,xs.reverse()]
}
function replace(e,k,f) {
  if (Number.isInteger(e)) return e < k ? e : f(e-k,k)
  if (isApp(e)) return app(replace(e.fn,k,f),replace(e.arg,k,f))
  return isLam(e) ? lam(replace(e.body,k+1,f)) : e
}
function batch(fn,xs,events,path) {
  let n = 0
  while (isLam(fn) && n < xs.length) {
    fn = fn.body
    n++
    events.push(path+'f'.repeat(xs.length-n)+'beta')
  }
  const body = replace(fn,0,(i,k) => i < n
    ? replace(xs[n-i-1],0,(j,d) => j+d+k)
    : i-n+k)
  return app(body,...xs.slice(n))
}

// Experiment-specific round cap. Depth resets on delta.
function run(e,fuel,events,visits,path = '') {
  let depth = fuel, rounds = 32
  while (depth > 0 && rounds > 0) {
    const [h,xs] = split(e)
    if (xs.length && depth < 2) return
    if (isLam(h) && xs.length) {
      e = batch(h,xs,events,path)
      depth--
      continue
    }
    if (bodies.has(h)) {
      events.push(path+'f'.repeat(xs.length)+'delta:'+h)
      e = app(bodies.get(h),...xs)
      depth = fuel
      rounds--
      continue
    }
    const rec = name(h)
    const pos = rec === 'Direct' ? 3 : rec === 'Dual' ? 4 : Infinity
    if (xs.length <= pos) return {out:e,cut:events.length}
    const before = events.length
    const tail = xs.slice(pos+1)
    const site = path+'f'.repeat(tail.length)
    visits.push(rec)
    const major = run(xs[pos],depth-1,events,visits,site+'m')
    if (!major) return
    const [ctor,fields] = split(major.out)
    const tag = name(ctor)
    if (pos === 3 && tag === 'C' && fields.length === 1) {
      e = app(xs[1],fields[0],...tail)
    } else if (pos === 4 && (tag === 'L' || tag === 'R') && !fields.length) {
      e = app(xs[tag === 'L' ? 1 : 2],...tail)
    } else {
      // The output retains the original major, so all events inside
      // it, including deeper misses, form the uncommitted suffix.
      return {out:e,cut:before}
    }
    assert.equal(major.cut,events.length)
    events.push(site+tag)
    depth -= 2
  }
}

// Replay the public log from scratch. The cut should yield the public
// result. Finishing the suffix can change only the demanded argument.
function check(e,depth = 40) {
  const events = [], visits = []
  const {out,cut} = run(e,depth,events,visits)
  let z = e
  for (let i = 0; i < events.length; i++) {
    if (i === cut) assert.deepEqual(z,out)
    const [next,ev] = step(z)
    assert.equal(ev,events[i])
    z = next
  }
  if (cut === events.length) assert.deepEqual(z,out)
  assert.equal(step(z),undefined)
  const [h,xs] = split(out), [k,ys] = split(z)
  assert.deepEqual(h,k)
  assert.equal(xs.length,ys.length)
  if (cut !== events.length) {
    assert.ok(['Direct','Dual'].includes(name(h)))
    const pos = name(h) === 'Direct' ? 3 : 4
    for (let i = 0; i < xs.length; ++i) {
      if (i === pos) assert.notDeepEqual(xs[i],ys[i])
      else assert.deepEqual(xs[i],ys[i])
    }
  }
  // Rerunning the public result repeats exactly the dropped events.
  const repeat = []
  assert.deepEqual(run(out,depth,repeat,[]),{out,cut:0})
  assert.deepEqual(repeat,events.slice(cut))
  const settled = []
  assert.deepEqual(run(z,depth,settled,[]),{out:z,cut:0})
  assert.deepEqual(settled,[])
  return {out,z,cut,events,visits}
}

// Exhaustive within this grammar by production count. Hidden loops,
// surplus arguments and different constructor levels are intentional.
const layers = [[0,field(1),left,right,'end']]
for (let n = 1; n <= 3; n++) {
  const row = []
  for (const x of layers[n-1]) {
    row.push(app(lam(0),x), app('id',x), app('copy',x),
      direct(lam(lam(1)),x,omega), dual(0,1,x), field(x))
  }
  for (let j = 0; j < n; j++) {
    for (const x of layers[j]) for (const y of layers[n-j-1]) {
      row.push(direct(lam(shift(y,1)),x),
        app('alias','N',y,app('id',y),omega,x))
    }
  }
  layers.push(row)
}

const stats = {sizes:layers.map(a=>a.length), terms:0, mixed:0, prefix:0, suffix:0,
  retained:0, split:0, underTwo:0, suffixIota:0, suffixDelta:0, fixed:0}
for (const row of layers) for (const x of row) {
  const {cut,events,visits} = check(x)
  stats.terms++
  if (visits.includes('Direct') && visits.includes('Dual')) stats.mixed++
  stats.prefix += cut
  stats.suffix += events.length-cut
  if (cut === events.length) continue
  stats.retained++
  if (cut) stats.split++
  const tail = events.slice(cut)
  if (tail.some(s=>/^[fm]*m[fm]*m/.test(s))) stats.underTwo++
  if (tail.some(s=>/^[fm]*[CLR]$/.test(s))) stats.suffixIota++
  if (tail.some(s=>s.includes('delta:'))) stats.suffixDelta++
}

// Independent controls for crossed selectors, discarded loops, capture
// avoidance, constructor arity, partial application and a one-step loop.
const crossed = dual(1,omega,left)
assert.deepEqual(check(crossed).events,['L'])
assert.deepEqual(check(dual(omega,0,right)).events,['R'])
assert.deepEqual(check(app(lam(0),crossed)).visits,['Dual'])
assert.deepEqual(check(app(lam('ok'),crossed)).visits,[])
assert.deepEqual(check(direct(lam(lam(1)),field(0))).out,lam(1))
assert.deepEqual(check(direct(lam(0),app('copy',0))).events,
  ['mfdelta:copy','mfdelta:make','mbeta','C','beta'])
for (const t of [dual(0,1,app(left,0)),direct(lam(0),app('C',0,1)),
  app('Dual@1','N',0,1,omega),app('Direct@0','M',lam(0),omega)]) {
  assert.deepEqual(check(t).events,[])
}
assert.equal(run(dual(omega,0,left),40,[],[]),undefined)
assert.equal(run(direct(lam(0),omega),40,[],[]),undefined)
assert.deepEqual(step(omega),[omega,'beta'])

// Fixed depth, growing batch length. Select the last of n arguments
// under alternating stuck recursors. A second batch at the top can
// vary the prefix and residual lengths independently.
function projection(n,x) {
  let fn = 0
  for (let i = 0; i < n; i++) fn = lam(fn)
  return app(fn,...Array(n-1).fill(1),x)
}
for (let n = 1; n <= 64; n++) {
  let stale = projection(n,0), normal = 0
  for (let k = 1; k <= 5; k++) {
    const wrap = k%2 ? x=>direct(lam(0),x) : x=>dual(0,1,x)
    stale = wrap(stale)
    normal = wrap(normal)
    for (const m of [0,1,17]) {
      const t = m ? projection(m,stale) : stale
      const fuel = k+2+Number(m>0)
      const {out,z,cut,events} = check(t,fuel)
      assert.equal(run(t,fuel-1,[],[]),undefined)
      assert.deepEqual(out,stale)
      assert.deepEqual(z,normal)
      assert.equal(cut,m)
      assert.equal(events.length,m+n)
      stats.fixed++
    }
  }
}

if (process.argv.includes('--check')) {
  assert.deepEqual(stats, {sizes:[5,80,2080,66880], terms:69045, mixed:26080,
    prefix:119732, suffix:75342, retained:29808, split:14004, underTwo:11956,
    suffixIota:11200, suffixDelta:26080, fixed:960})
  console.log('Active step traces matched 69,045 public runs, with 29,808 nonempty residuals. '+
    'All 960 fixed-depth controls passed.')
} else {
  console.log(JSON.stringify(stats,null,2))
}
