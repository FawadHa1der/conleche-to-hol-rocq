// Equality on the ordinary arrow image. De Bruijn variables are numbers,
// applications are pairs, and a lambda stores its annotation and body.
// Only atoms in a type are reduced modulo two.
import assert from 'node:assert/strict'
const pair=Array.isArray, abs=t=>typeof t==='object' && !pair(t)
const lam=(a,b)=>({a,b}), id=a=>lam(a,0)
const eq=(a,b)=>pair(a) ? pair(b)&&eq(a[0],b[0])&&eq(a[1],b[1]) :
  !pair(b)&&(a&1)===(b&1)
const same=(t,u)=>pair(t) ? pair(u)&&same(t[0],u[0])&&same(t[1],u[1]) :
  abs(t) ? abs(u)&&eq(t.a,u.a)&&same(t.b,u.b) : t===u
const size=a=>pair(a) ? 1+size(a[0])+size(a[1]) : 9
const nodes=t=>pair(t) ? 1+nodes(t[0])+nodes(t[1]) : abs(t) ? 1+size(t.a)+nodes(t.b) : 1
const height=a=>pair(a) ? 1+Math.max(height(a[0]),height(a[1])) : 0
const right=a=>pair(a) ? 1+right(a[1]) : 0

function bill(a,b) {
  if (!pair(a)) return pair(b) ? 3 : eq(a,b) ? 1 : 7
  if (!pair(b)) return 2+right(a)
  if (size(a)<=256 && eq(a,b)) return 1
  return 1+Math.max(bill(a[0],b[0]),eq(a[0],b[0]) ? bill(a[1],b[1]) : 0)
}
function price(t,u,a) {
  if (nodes(t)<=256 && same(t,u)) return 1
  if (abs(t)&&abs(u)) return 1+Math.max(bill(a[0],a[0]),price(t.b,u.b,a[1]))
  return 1+Math.max(2,right(a),bill(a,a))
}

const ok=1, loose=2, expected=3, mismatch=4
function infer(g,t) {
  if (typeof t==='number') return t<g.length ? [1,ok,g[t]] : [1,loose]
  if (abs(t)) {
    const [f,c,b]=infer([t.a,...g],t.b)
    return [Math.max(2,f),c,c===ok ? [t.a,b] : undefined]
  }
  const [f,c,a]=infer(g,t[0])
  if (c!==ok) return [f,c]
  if (!pair(a)) return [Math.max(3,f),expected]
  const [h,d,b]=infer(g,t[1]), n=Math.max(f,h,2)
  if (d!==ok) return [n,d]
  return [Math.max(n,1+bill(a[0],b)),eq(a[0],b) ? ok : mismatch,a[1]]
}
function forecast(g,t,u) {
  const [f,c,a]=infer(g,t)
  if (c!==ok) return [f,c]
  const [h,d,b]=infer(g,u)
  if (d!==ok) return [Math.max(f,h),d]
  const n=Math.max(f,h,bill(a,b))
  if (!eq(a,b)) return [n,mismatch]
  const raw=price(t,u,a)
  assert.ok(raw<=3+height(a))
  assert.equal(raw,price(u,t,b))
  return [Math.max(n,raw),ok,raw]
}

// Separate fuel experiment. Traverse the paired syntax left first.
// A fresh 256-node budget applies at each entry, including subterms.
function alpha(t,u,type) {
  let rem=256
  const work=[[t,u,type]]
  while (work.length) {
    const [x,y,ty]=work.pop()
    if (--rem<0) return false
    if (pair(x)) {
      if (!pair(y)) return false
      work.push([x[1],y[1],ty],[x[0],y[0],ty])
    } else if (abs(x)) {
      if (!abs(y)) return false
      work.push([x.b,y.b,false],[x.a,y.a,true])
    } else if (typeof y!=='number') return false
    else if (ty) {
      rem-=8
      if (rem<0 || (x&1)!==(y&1)) return false
    } else if (x!==y) return false
  }
  return true
}
// Ordered type traversal, returning mismatch as soon as the domain fails.
function convert(a,b,f) {
  if (!f) return 0
  if (alpha(a,b,true)) return ok
  if (!pair(a)) return f<(pair(b) ? 3 : 7) ? 0 : mismatch
  if (!pair(b)) {
    while (pair(a)) { --f; a=a[1] }
    return f<2 ? 0 : mismatch
  }
  const dom=convert(a[0],b[0],f-1)
  return dom===ok ? convert(a[1],b[1],f-1) : dom
}
function tryInfer(g,t,f) {
  if (!f) return [0]
  if (typeof t==='number') return t<g.length ? [ok,g[t]] : [loose]
  if (abs(t)) {
    if (f<2) return [0]
    const [c,b]=tryInfer([t.a,...g],t.b,f)
    return c===ok ? [ok,[t.a,b]] : [c]
  }
  const [c,a]=tryInfer(g,t[0],f)
  if (c!==ok) return [c]
  if (!pair(a)) return [f<3 ? 0 : expected]
  if (f<2) return [0]
  const [d,b]=tryInfer(g,t[1],f)
  return d===ok ? [convert(a[0],b,f-1),a[1]] : [d]
}
function checkedAt(g,t,u,f) {
  const [c,a]=tryInfer(g,t,f)
  if (c!==ok) return c
  const [d,b]=tryInfer(g,u,f)
  if (d!==ok) return d
  const e=convert(a,b,f)
  return e===ok ? (rawAt(t,u,a,f) ? ok : 0) : e
}
function rawAt(t,u,a,f) {
  if (!f) return false
  if (alpha(t,u,false)) return true
  if (abs(t)&&abs(u))
    return convert(t.a,u.a,f-1)===ok&&rawAt(t.b,u.b,a[1],f-1)
  if (f<3 || convert(a,a,f-1)!==ok) return false
  let left=f-1
  while (pair(a)) { if (!left--) return false; a=a[1] }
  return true
}
function simple(g,t) {
  if (typeof t==='number') return g[t]
  if (abs(t)) {
    const a=simple([t.a,...g],t.b)
    if (a!==undefined) return [t.a,a]
  } else {
    const a=simple(g,t[0]), b=simple(g,t[1])
    if (pair(a)&&b!==undefined&&eq(a[0],b)) return a[1]
  }
}

const r=n=>n ? [n%2,r(n-1)] : 0
const l=n=>n ? [l(n-1),n%2] : 0
const wide=n=>n ? [wide(n-1),wide(n-1)] : 1
const nest=(d,i)=>d ? lam(0,nest(d-1,i+1)) : i
const cross=[id([0,0]),id(2)], bad=[id(0),id(1)]
const boundary=m=>lam(r(24),m===2 ? [1,[1,2]] : [1,[1,[1,2]]])
const slots=[[0,0],0]
assert.equal(nodes(boundary(2)),255)
assert.equal(nodes(boundary(3)),257)
const cases=[
  [[0,2],0,1], [[],id(0),id(2)], [[],id(0),cross], [[],cross,cross],
  [slots,[0,1],1], [slots,0,lam(2,[1,0])], [slots,lam(0,[1,0]),0],
  [[],lam(0,lam(2,1)),lam(2,lam(0,0))],
  [slots,boundary(2),boundary(2)], [slots,boundary(3),boundary(3)],
  [[r(29),r(29)],0,1], [[l(29),l(29)],0,1], [[wide(5),wide(5)],0,1],
  [[l(29)],0,0], [[],id(l(29)),id(l(29))],
  [[0,0],nest(26,0),nest(26,1)], [[0,0],nest(26,0),nest(26,0)],
  [[[l(29),0],l(29),0],[0,1],2],
  [[0,1],0,1], [[0,r(12)],0,1], [[0,r(12)],1,0],
  [[[0,r(8)],[1,r(8)]],0,1], [[r(12),[0,1]],0,1],
  [[],bad,bad], [[],bad,4], [[],4,bad], [[0],[0,5],5],
  [[[0,1]],[0,5],0], [[0],lam(1,3),[0,5]], [[0],id(2),[0,5]]
]
const ty=a=>pair(a) ? '(pi '+ty(a[0])+' '+ty(a[1])+')' : (a&1?'pos':'neg')
const tm=t=>typeof t==='number' ? '(EBVar '+t+')' : pair(t) ?
  '(EApp '+tm(t[0])+' '+tm(t[1])+')' : '(fn '+ty(t.a)+' '+tm(t.b)+')'
const prelude=`From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import SwitchKey BodyChecks.
Import ListNotations.
Definition neg := tag_type false.
Definition pos := tag_type true.
Definition pi := EPi NameAnon BDefault.
Definition fn := ELam NameAnon BDefault.
Definition ctx (tys:list expr) := fold_right (fun a g => push_binding g a None) empty_context tys.
Definition status {A} (x:result A) :=
  match x with
  | Decline OutOfFuel => 0 | Accept _ => 1
  | Reject LooseBoundVariable => 2 | Reject ExpectedPi => 3
  | Reject TypeMismatch => 4 | _ => 9
  end.
Definition raw_status (x:result bool) :=
  match x with Accept false => 5 | _ => status x end.
Definition readings f (p:nat -> nat) := [p (f-1); p f; p (f+3)].`

// The evaluator branches twice on nested imax. Keep routine direct
// computations quick and make the full depth-29 run explicit.
function controls(emit) {
  const full=process.argv.includes('--deep')
  if (emit) console.log(prelude)
  let checked=0, raw=0
  for (const [ctx,t,u] of cases) {
    const g=!full && ctx.length===2 && right(ctx[0])===29 ? [r(15),r(15)] : ctx
    const [f,c,bound]=forecast(g,t,u)
    const args=' n ds [] (ctx ['+g.map(ty).join(';')+']) '+tm(t)+' '+tm(u)
    const check=(name,h,call,code)=>{
      if (emit) console.log('Example '+name+' : readings '+h+' (fun n => '+call+args+
        ')) = [0;'+code+';'+code+']. Proof. vm_compute. reflexivity. Qed.')
    }
    check('checked'+(++checked),f,'status (check_defeq',c)
    // A malformed but alpha-identical pair can also return true immediately.
    if (bound || alpha(t,u,false)) check('raw'+(++raw),bound??1,'raw_status (defeq',ok)
  }
  return {checked,raw,calls:3*(checked+raw)}
}

function experiment() {
  const stats={verdicts:[0,0,0,0,0],checkedFuel:0,rawFuel:0,sharp:0,asymmetric:0}
  function visit(g,t,u) {
    const [f,c,bound]=forecast(g,t,u), [h,d]=forecast(g,u,t)
    ++stats.verdicts[c]
    if (f!==h || c!==d) ++stats.asymmetric
    const a=simple(g,t), b=simple(g,u)
    assert.equal(c===ok,a!==undefined&&b!==undefined&&eq(a,b))
    for (let n=0;n<=f+2;++n) {
      ++stats.checkedFuel
      assert.equal(checkedAt(g,t,u,n),n<f ? 0 : c)
    }
    if (c!==ok) return
    if (bound===3+height(a)) ++stats.sharp
    for (let n=0;n<=bound+2;++n) {
      ++stats.rawFuel
      assert.equal(rawAt(t,u,a,n),n>=bound)
    }
  }
  for (const test of cases) visit(...test)
  const ts=[0,1,2,id(0),id(2),id(1),cross,bad,lam(0,1),lam(2,1),
    [0,1],[1,0],[0,2],[1,2],lam(0,[1,0]),lam(0,lam(0,1))]
  const types=[0,1,2,[0,0],[0,1],[2,3],[[0,0],0],r(8),l(26)]
  for (const a of types) for (const b of types)
    for (const t of ts) for (const u of ts) visit([a,b],t,u)
  for (let depth=0;depth<=50;++depth) {
    const t=nest(depth,0), u=nest(depth,1)
    assert.equal(forecast([2,0],t,u)[0],depth+3)
    visit([2,0],t,u)
    visit([2,0],t,t)
  }
  return stats
}
const emit=process.argv.includes('--emit')
const counts=controls(emit)
if (!emit) {
  const stats={counts,...experiment()}
  if (process.argv.includes('--check')) assert.deepEqual(stats,{
    counts:{checked:30,raw:19,calls:147},
    verdicts:[0,2099,4862,3441,10466],
    checkedFuel:141631,rawFuel:12284,sharp:254,asymmetric:4033
  })
  console.log(stats)
}
