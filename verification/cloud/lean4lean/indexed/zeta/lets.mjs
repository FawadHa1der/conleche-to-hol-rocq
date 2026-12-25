// Independent de Bruijn experiments. Run with node zeta/lets.mjs.
// This models substitution and head-let syntax, not admission, WHNF or typing.
import assert from 'node:assert/strict'

// Natural numbers are bound-variable indices. Names, flags and levels
// that do not affect the binding structure are abstracted away.
const app = (f,x)=>['app',f,x]
const lam = (a,b)=>['lam',a,b]
const lets = (a,v,b)=>['let',a,v,b]
const meta = x=>['meta',x]
const binds = new Set(['lam','pi','let'])
function walk(e,at,depth=0) {
  if (typeof e==='number') return at(e,depth)
  const [tag,...args] = e
  return [tag,...args.map((a,j)=>
    walk(a,at,depth+Number(binds.has(tag) && j===args.length-1)))]
}

const shift = (x,k)=>walk(x,(j,d)=>j<d ? j : j+k)
function substitution(lift) {
  return (i,x,e)=>walk(e,(j,d)=>{
    const target = i+d
    return j===target ? lift(x,target) : j-Number(j>target)
  })
}
const subst = substitution(shift)
function exchange(s,i,x,v,b) {
  return [s(i,x,s(i,v,b)), s(i,s(0,x,v),s(i+1,x,b))]
}

// Dropping the lift on insertion captures the open variable of x.
const B = ['const']
const naive = substitution(x=>x)
// With x = #0, both orders agree even in the broken implementation.
// The independently predicted binder index catches the shared error.
assert.deepEqual(exchange(subst,0,0,B,lam(B,2)),[lam(B,1),lam(B,1)])
assert.deepEqual(exchange(naive,0,0,B,lam(B,2)),[lam(B,0),lam(B,0)])
// With x = #1, the two broken orders also disagree with each other.
const witness = [0,1,B,lam(B,2)]
assert.deepEqual(exchange(subst,...witness),[lam(B,2),lam(B,2)])
assert.deepEqual(exchange(naive,...witness),[lam(B,1),lam(B,B)])

let seed = 0x4c455453
function pick(n) {
  seed = (Math.imul(1664525,seed)+1013904223)>>>0
  return Math.floor(n*seed/2**32)
}
const atoms = ['free','mvar','sort','const','lit']
function term(depth) {
  const child = ()=>term(depth-1)
  switch (depth ? pick(10) : pick(4)) {
    case 0: return [atoms[pick(atoms.length)]]
    case 4: return app(child(),child())
    case 5: return lam(child(),child())
    case 6: return ['pi',child(),child()]
    case 7: return lets(child(),child(),child())
    case 8: return ['proj',child()]
    case 9: return meta(child())
    default: return pick(10)
  }
}
const samples = 25000
for (let t=0;t<samples;++t) {
  const i = pick(6), x = term(3), v = term(4), b = term(5)
  assert.deepEqual(...exchange(subst,i,x,v,b))
}

// Record one unit of depth as metadata per contracted let. Stop at
// the first other head, even if it contains let subexpressions.
function reduce(k,e) {
  if (!k) return e
  if (e[0]==='meta') return meta(reduce(k-1,e[1]))
  if (e[0]==='let') return meta(reduce(k-1,subst(0,e[2],e[3])))
  return e
}
const A = ['sort']
const twice = x=>lam(A,app(x,app(x,0)))
const alias = x=>lets(B,x,0)
const ignored = lets(B,0,1)
const duplicated = lets(B,0,twice(1))
function repeat(f,n,x) {
  for (let i=0;i<n;++i) x=f(x)
  return x
}
const maxDepth = 128
for (let k=0;k<=maxDepth;++k) {
  const x = term(4)
  for (const [test,residual,opened] of [[ignored,0,x],[duplicated,twice(1),twice(shift(x,1))]]) {
    const body = repeat(alias,k,test)
    assert.deepEqual(reduce(k,body),repeat(meta,k,test))
    assert.deepEqual(reduce(k+1,body),repeat(meta,k+1,residual))
    const run = reduce(k+1,subst(0,x,body))
    assert.deepEqual(run,repeat(meta,k+1,opened))
    assert.deepEqual(run,subst(0,x,reduce(k+1,body)))
  }
}
console.log({samples,seed:'0x4c455453',naiveCapture:true,aliasPairs:maxDepth+1})

// Compare the depth bound with direct substitution. An environment
// records a cost for each variable. Only metadata *before* a future
// let counts. Neither types nor lambdas cause a head substitution.
function grade(e,env=[]) {
  if (typeof e==='number') return env[e] ?? 0
  if (e[0]==='meta') {
    const d=grade(e[1],env)
    return d===0 ? 0 : d+1
  }
  if (e[0]==='let') return 1+grade(e[3],[grade(e[2],env),...env])
  return 0
}
function weight(e) {
  if (e[0]==='meta') return 1+weight(e[1])
  if (e[0]==='let') return 1+weight(e[2])+weight(e[3])
  return 0
}
const bare=e=>e[0]==='meta'?bare(e[1]):e
const ready=(k,e)=>bare(reduce(k,e))[0]!=='let'
function verify(e) {
  const d=grade(e), bound=weight(e)
  assert.ok(d<=bound)
  assert.ok(ready(d,e))
  if (d>0) assert.ok(!ready(d-1,e))
  assert.deepEqual(reduce(d,e),reduce(bound+1,e))
}
// Reaching an alias and discarding it have different costs.
const stack=repeat(alias,12,0)
assert.equal(grade(lets(B,stack,0)),13)
assert.equal(grade(lets(B,stack,1)),1)
assert.equal(grade(lets(B,stack,meta(0))),14)
assert.equal(grade(lets(B,meta(0),0)),1)
// A one-step equality is *not* a sound stopping criterion.
const delayed=meta(alias(0))
assert.deepEqual(reduce(0,delayed),reduce(1,delayed))
assert.notDeepEqual(reduce(1,delayed),reduce(2,delayed))
const trials=20000
for (let i=0;i<trials;++i) {
  const v=term(4), b=term(5)
  verify([b,lets(A,v,b),lets(A,v,meta(lets(B,b,1))),meta(alias(v))][i%4])
}
console.log({trials,earlyEqualityIsUnsafe:true})
