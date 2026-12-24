// Source-side test data for AtomInfer, AtomCheck and AtomAdmit.
// A type is a number (its low bit selects the fibre) or a pair.
// A term is a de Bruijn index, a lambda object or an application pair.
import assert from 'node:assert/strict'

const pair=Array.isArray
const lam=(a,b)=>({a,b})
const id=a=>lam(a,0)
const eq=(a,b)=>pair(a) ? pair(b)&&eq(a[0],b[0])&&eq(a[1],b[1]) :
  !pair(b)&&(a&1)===(b&1)
const nodes=a=>pair(a) ? 1+nodes(a[0])+nodes(a[1]) : 9
const right=a=>pair(a) ? 1+right(a[1]) : 0
function cost(a,b) {
  if (!pair(a)) return pair(b) ? 3 : eq(a,b) ? 1 : 7
  if (!pair(b)) return 2+right(a)
  if (nodes(a)<=256 && eq(a,b)) return 1
  return 1+Math.max(cost(a[0],b[0]),eq(a[0],b[0]) ? cost(a[1],b[1]) : 0)
}

// Public fuel counts the first entry into the checker. Checking a
// subterm structurally does not consume another level.
const loose=2, expected=3, mismatch=4
function analyze(g,t) {
  if (typeof t==='number') return t<g.length ?
    {f:1,ty:g[t],code:1} : {f:1,code:loose}
  if (!pair(t)) {
    const s=analyze([t.a,...g],t.b)
    const f=Math.max(2,s.f)
    return s.ty===undefined ? {...s,f} : {f,ty:[t.a,s.ty],code:1}
  }
  const fn=analyze(g,t[0])
  if (fn.ty===undefined) return fn
  if (!pair(fn.ty)) return {f:Math.max(3,fn.f),code:expected}
  const x=analyze(g,t[1]), base=Math.max(fn.f,2,x.f)
  if (x.ty===undefined) return {...x,f:base}
  const [d,b]=fn.ty, f=Math.max(base,1+cost(d,x.ty))
  return eq(d,x.ty) ? {f,ty:b,code:1} : {f,code:mismatch}
}
function target(s,a) {
  const f=Math.max(s.f,2,s.ty===undefined ? 0 : cost(s.ty,a))
  const code=s.ty===undefined ? s.code : eq(s.ty,a) ? 1 : mismatch
  return {f,code}
}
function scoped(t,n) {
  return typeof t==='number' ? t<n : pair(t) ?
    scoped(t[0],n)&&scoped(t[1],n) : scoped(t.b,n+1)
}

// A second, unmetered type computation. It may inspect a bad argument
// even when the function has no arrow type.
function simple(g,t) {
  if (typeof t==='number') return g[t]
  if (pair(t)) {
    const a=simple(g,t[0]), b=simple(g,t[1])
    if (pair(a) && b!==undefined && eq(a[0],b)) return a[1]
    return
  }
  const b=simple([t.a,...g],t.b)
  if (b!==undefined) return [t.a,b]
}
const comb=n=>n ? [n%2,comb(n-1)] : 0
const loop=lam(0,[0,0])
const good=[id([0,0]),id(2)]
const cases=[
  [[],id(0),[0,0]], [[],id(0),[0,1]], [[],id(0),0],
  [[],[id(0),id(0)],[0,0]], [[],good,[0,0]], [[],[loop,loop],0],
  [[],[id([0,1]),id(0)],[0,1]], [[],lam([0,1],lam(2,[1,0])),[[0,1],[0,1]]],
  [[],lam(0,lam(1,1)),[0,[1,0]]], [[],id(0),comb(12)],
  [[],0,1], [[],lam(0,3),1], [[0],[0,7],1], [[[0,1]],[0,7],1],
  [[[0,1],2],[0,1],3], [[[0,1],1],[0,1],1], [[2],lam(0,1),[0,0]],
  [[0],lam([0,1],[0,1]),[[0,1],1]],
  [[comb(24)],0,comb(24)], [[comb(25)],0,comb(25)], [[comb(29)],0,comb(29)],
  [[comb(12)],0,1], [[1],0,comb(12)], [[[comb(25),0],comb(25)],[0,1],0]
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
Definition result_at ty (r:result expr) :=
  match r with Accept e => if expr_eqb e ty then 1 else 8 | _ => status r end.
Definition readings f (p:nat -> nat) := [p (f-1); p f; p (f+3)].`

function controls(emit) {
  let count=0, admissions=0
  const check=(call,{f,code})=>{
    ++count
    if (emit) console.log('Example sample'+count+' : readings '+f+
      ' (fun n => '+call+') = [0;'+code+';'+code+']. Proof. vm_compute. reflexivity. Qed.')
  }
  if (emit) console.log(prelude)
  for (const [g,t,a] of cases) {
    const s=analyze(g,t), q=target(s,a)
    const args=' n ds [] (ctx ['+g.map(ty).join(';')+']) '+tm(t)
    check('result_at '+ty(s.ty??0)+' (infer'+args+')',s)
    check('status (check'+args+' '+ty(a)+')',q)
    if (!g.length && scoped(t,0)) {
      for (const kind of ['InputOpaque','InputTheorem','InputDefinition HintOpaque']) {
        ++admissions
        const decl=kind+' fresh [] '+ty(a)+' '+tm(t)+
          (kind==='InputOpaque'?' false':kind==='InputTheorem'?'':' InputSafe')
        check('status (admit n ds ('+decl+'))',kind==='InputTheorem' ?
          {...q,f:Math.max(q.f,right(a))} : q)
      }
    }
  }
  // Test whether the height allowance is attained. Two different
  // assumption slots have the same type. Compare them under d lambdas.
  const nest=(d,i)=>d ? lam(0,nest(d-1,i+1)) : i
  for (let d=0;d<=40;++d)
    check('status (check_defeq n ds [] (ctx [neg;neg]) '+tm(nest(d,0))+' '+tm(nest(d,1))+')',
      {f:d+3,code:1})
  // Raw reflexivity is possible even on ill-typed programs.
  const bad=tm([id(0),id(0)])
  check('status (defeq n ds [] empty_context '+bad+' '+bad+')',{f:1,code:1})
  check('status (check_defeq n ds [] empty_context '+bad+' '+bad+')',{f:4,code:mismatch})
  return {total:count, admissions, calls:3*count}
}
const emit=process.argv.includes('--emit')
const stats=controls(emit)
if (!emit) {
  const terms=[0,1,2,id(0),id(1),id([0,1]),good,loop]
  const types=[0,1,2,[0,1],[2,3],[1,0],[[0,1],2],[2,[1,1]]]
  const counts=[0,0,0,0,0]
  for (const a of types) for (const b of types) {
    const g=[a,b]
    for (const f of terms) for (const x of terms)
      for (const t of [[f,x],lam(b,[f,x]),[lam(a,f),x],[f,lam(a,x)]]) {
        const s=analyze(g,t)
        ++counts[s.code]
        assert.deepEqual(s.ty,simple(g,t))
        assert.equal(target(s,b).code===1,s.ty!==undefined && eq(s.ty,b))
      }
  }
  if (process.argv.includes('--check')) {
    assert.deepEqual(stats,{total:121,admissions:30,calls:363})
    assert.deepEqual(counts,[0,868,1808,4888,8820])
  }
  console.log({stats,counts})
}
