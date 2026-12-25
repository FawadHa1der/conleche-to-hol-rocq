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
