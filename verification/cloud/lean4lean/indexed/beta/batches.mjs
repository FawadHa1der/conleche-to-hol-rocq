// Finite syntax model of lambda batching. The independent substitution
// uses one simultaneous environment with de Bruijn indices. No WHNF,
// admission, native callbacks or LeanPort types are implemented here.
import assert from 'node:assert/strict'
const lam=b=>[b], app=(f,x)=>[f,x]
const isLam=e=>Array.isArray(e) && e.length===1
const I=lam(0)
function walk(e,f,d=0) {
  if(typeof e==='number') return f(e,d)
  return isLam(e)?lam(walk(e[0],f,d+1)):app(...e.map(t=>walk(t,f,d)))
}
const lift=(e,k)=>walk(e,(i,d)=>i<d?i:i+k)
function apply(e,vs) {
  return walk(e,(i,d)=>i<d?i:
    i-d<vs.length?lift(vs[i-d],d):i-vs.length)
}
function batch(head,args) {
  let i=0
  while(isLam(head) && i<args.length) {
    head=head[0]
    i++
  }
  const body=apply(head,args.slice(0,i).reverse())
  return {count:i,guard:i===args.length || head!==i,
          expr:args.slice(i).reduce(app,body)}
}
function trial(head,args,x) {
  const before=batch(head,args)
  const after=batch(apply(head,[x]),args.map(a=>apply(a,[x])))
  const early=apply(before.expr,[x])
  if(before.guard) {
    assert.equal(before.count,after.count)
    assert.deepEqual(early,after.expr)
  }
  return [before.guard,before.count,after.count,early,after.expr]
}
assert.deepEqual(trial(lam(1),[I,I],I),[false,1,2,app(I,I),I])
assert.deepEqual(trial(lam(lam(1)),[I,I],I),[true,2,2,I,I])
let seed=0x42415443
function pick(n) {
  seed=(Math.imul(1664525,seed)+1013904223)>>>0
  return Math.floor(n*seed/2**32)
}
function term(n) {
  if(!n || !pick(3))return pick(8)
  return pick(2)?lam(term(n-1)):app(term(n-1),term(n-1))
}
let guarded=0, lengthened=0
const samples=30000
for(let i=0;i<samples;i++) {
  const head=lam(term(5)), x=term(4)
  const args=Array.from({length:1+pick(5)},()=>term(3))
  const [ok,n,m]=trial(head,args,x)
  if(ok) guarded++
  if(m>n) lengthened++
}
assert.ok(lengthened>0 && guarded>0)
console.log({seed:'0x42415443',samples,guarded,lengthened})
