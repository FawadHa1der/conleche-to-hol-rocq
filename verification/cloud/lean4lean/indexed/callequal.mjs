// Raw and public conversion for monomorphic global calls. --emit replays
// selected readings through LeanPort itself. All global tables are
// installed by check_declarations. No theorem or audit data are read.
import assert from 'node:assert/strict'
const ok=1,no=2,mismatch=3,missing=4,loose=5
const max=Math.max, seq=n=>Array.from({length:n},(_,i)=>i)
const B=0, P=Symbol('Prop'), pi=a=>[a,a]
const L=n=>n?[L(n-1),B]:B, R=n=>n?[B,R(n-1)]:B
const left=a=>a?1+left(a[0]):0, right=a=>a?1+right(a[1]):0
const size=a=>a?1+size(a[0])+size(a[1]):3
const same=(a,b)=>a===b||!!a&&!!b&&same(a[0],b[0])&&same(a[1],b[1])
const id=a=>({a}), ref=i=>({i}), call=(i,t)=>[ref(i),t]
const nest=(i,t,d)=>d?call(i,nest(i,t,d-1)):t
const app=Array.isArray, lam=t=>t?.a!==undefined, slot=t=>typeof t==='number'
const count=t=>app(t)?2+count(t[1]):lam(t)?2+size(t.a):1
const identical=(t,u)=>t===u||(app(t)?app(u)&&t[0].i===u[0].i&&identical(t[1],u[1]):
  lam(t)?lam(u)&&same(t.a,u.a):!slot(t)&&t.i===u.i)
// Environments have one local slot and numeric global names.
// Only the outer global must be present for unchecked inference.
const guess=(e,t)=>app(t)?e.ds[t[0].i].cod:lam(t)?pi(t.a):slot(t)?e.slot:e.ds[t.i].ty
function bill(a,b) {
  if (size(a)<=256&&same(a,b)) return 1
  if (!a) return 5
  if (!b) return 4+right(a[0])
  return 1+max(bill(a[0],b[0]),same(a[0],b[0])?bill(a[1],b[1]):0)
}
function infer(e,t) {
  if (slot(t)) return t?[1,loose]:[1,ok,e.slot]
  if (lam(t)) return [2,ok,pi(t.a)]
  if (!app(t)) return e.ds[t.i]?[1,ok,e.ds[t.i].ty]:[1,missing]
  const {dom,cod}=e.ds[t[0].i], [f,c,x]=infer(e,t[1])
  if (c!==ok) return [max(f,2),c]
  return [max(f,1+bill(dom,x)),same(dom,x)?ok:mismatch,cod]
}
function raw(e,t,u) {
  if (count(t)<=256&&identical(t,u)) return [1,ok]
  if (lam(t)&&lam(u)) return [1+bill(t.a,u.a),same(t.a,u.a)?ok:no]
  const a=guess(e,t), b=guess(e,u)
  return [1+max(2,1+right(a),bill(a,b)),same(a,b)?ok:no]
}
function checked(e,t,u) {
  const [f,c,a]=infer(e,t)
  if (c!==ok) return [f,c]
  const [g,d,b]=infer(e,u)
  if (d!==ok) return [max(f,g),d]
  const cost=max(f,g,bill(a,b))
  return same(a,b)?[max(cost,raw(e,t,u)[0]),ok]:[cost,mismatch]
}

// Independent fuel-metered traversal of this fragment, including the
// 256-node alpha shortcut, first error and the unchecked argument skip.
function alpha(t,u,ty) {
  let fuel=256
  const work=[[t,u,ty]]
  while (work.length) {
    const [x,y,type]=work.pop()
    if (--fuel<0) return false
    if (type) {
      if (!x||!y) {
        if (x!==y || (fuel-=2)<0) return false
      } else work.push([x[1],y[1],true],[x[0],y[0],true])
    } else if (app(x)) {
      if (!app(y)) return false
      work.push([x[1],y[1],false],[x[0],y[0],false])
    } else if (lam(x)) {
      if (!lam(y)) return false
      work.push([0,0,false],[x.a,y.a,true])
    } else if (slot(x)?x!==y:x.i!==y.i) return false
  }
  return true
}
function reaches(a,f) {
  while (a) { a=a[1]; --f }
  return f>0
}
function compare(a,b,f) {
  if (!f) return 0
  if (a===P) return f>=4?no:0
  if (b===P) return reaches(a,f-2)?no:0
  if (alpha(a,b,true)) return ok
  const d=compare(a?a[0]:P,b?b[0]:P,f-1)
  return d===ok?compare(a[1],b[1],f-1):d
}
function read(e,t,f,checking=true) {
  if (!f) return [0]
  if (slot(t)) return t?[loose]:[ok,e.slot]
  if (lam(t)) return checking&&f<2?[0]:[ok,pi(t.a)]
  if (!app(t)) return e.ds[t.i]?[ok,e.ds[t.i].ty]:[missing]
  const [c,ty]=read(e,t[0],f,checking)
  if (c!==ok) return [c]
  if (f<2) return [0]
  if (checking) {
    const [d,x]=read(e,t[1],f)
    if (d!==ok) return [d]
    const r=compare(ty[0],x,f-1)
    if (r!==ok) return [r?mismatch:0]
  }
  return [ok,ty[1]]
}
function convert(e,t,u,f) {
  if (!f) return 0
  if (alpha(t,u,false)) return ok
  if (lam(t)&&lam(u)) return compare(t.a,u.a,f-1)
  const [c,a]=read(e,t,f-1,false)
  if (c!==ok) return c
  if (f<3||!reaches(a,f-1)) return 0
  const [d,b]=read(e,u,f-1,false)
  return d===ok?compare(a,b,f-1):d
}
function check(e,t,u,f) {
  const [c,a]=read(e,t,f)
  if (c!==ok) return c
  const [d,b]=read(e,u,f)
  if (d!==ok) return d
  const r=compare(a,b,f)
  return r===ok?convert(e,t,u,f):r?mismatch:0
}

const emit=process.argv.includes('--emit')
const print=x=>{if(emit) console.log(x)}
const stats={pairs:0,rounds:0,rawTrueCheckedReject:0,rawSkew:0,orderError:0,
  accepted:0,controls:0,rows:0}
function probe(e,t,u,label) {
  const p=raw(e,t,u), q=raw(e,u,t), r=checked(e,t,u), s=checked(e,u,t)
  assert.equal(p[1],q[1])
  assert.equal(r[1]===ok,s[1]===ok)
  if (r[1]===ok) { assert.equal(p[1],ok); ++stats.accepted }
  if (p[1]===ok&&r[1]!==ok) ++stats.rawTrueCheckedReject
  if (p[0]!==q[0]) ++stats.rawSkew
  if (r[1]!==s[1]) ++stats.orderError
  ++stats.pairs
  const costs=[p,q,r,s], high=max(...costs.map(([n])=>n))
  const rows=[]
  for (const f of seq(high+2)) {
    const row=costs.map(([n,c])=>f<n?0:c)
    assert.equal(convert(e,t,u,f),row[0])
    assert.equal(convert(e,u,t,f),row[1])
    assert.equal(check(e,t,u,f),row[2])
    assert.equal(check(e,u,t,f),row[3])
    ++stats.rounds
    if (label&&(high<=10||f<=2||costs.some(([n])=>Math.abs(f-n)<=1))) rows.push([f,...row])
  }
  if (label) {
    ++stats.controls
    stats.rows+=rows.length
    if (emit) control(e,t,u,label,rows)
  }
  return costs
}

// Tags are assumption, abbreviation, theorem, opaque and definition
// with HintOpaque. Every non-identity result has a constant body or
// is declared as an axiom. Type checking is run before any reading.
const op=(kind,dom,cod=dom,value)=>({kind,dom,cod,ty:[dom,cod],value})
const constant=(kind,dom,a)=>op(kind,dom,pi(a),a)
const env=(slot,...ds)=>({slot,ds})
const fmt=rows=>JSON.stringify(rows).replaceAll(',',';')
function tree(a) {
  if (!a) return 'B'
  if (same(a[0],a[1])) return '(dbl '+tree(a[0])+')'
  return '(arr '+tree(a[0])+' '+tree(a[1])+')'
}
function term(t) {
  if (slot(t)) return '(EBVar '+t+')'
  if (lam(t)) return '(ident '+tree(t.a)+')'
  if (!app(t)) return '(ref '+t.i+')'
  const i=t[0].i
  let n=0
  while (app(t)&&t[0].i===i) { ++n; t=t[1] }
  return '(nest '+n+' '+i+' '+term(t)+')'
}
function control(e,t,u,label,rows) {
  const fuel=max(4,...e.ds.map(x=>1+right(x.ty)))
  const ds=e.ds.map(({kind,dom,ty,value},i)=>{
    const body=value===undefined?'(EBVar 0)':'(ident '+tree(value)+')'
    return 'submit '+kind+' '+i+' '+tree(ty)+' (lam '+tree(dom)+' '+body+')'
  })
  print('Example '+label+' : replay '+fuel+' ['+ds.join(';')+'] '+tree(e.slot)+' '+
    term(t)+' '+term(u)+' '+fmt(rows.map(r=>r[0]))+' = '+fmt(rows)+
    '. Proof. vm_compute. reflexivity. Qed.')
}
print(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.
Definition arr := EPi NameAnon BDefault.
Definition B := arr (ESort LZero) (EBVar 0).
Definition dbl a := arr a a.
Definition lam := ELam NameAnon BDefault.
Definition ident a := lam a (EBVar 0).
Definition key (i:nat) := NameNum NameAnon (N.of_nat (80+i)).
Definition ref i := EConst (key i) [].
Fixpoint nest n i arg :=
  match n with 0=>arg | S k=>EApp (ref i) (nest k i arg) end.
Definition submit s i ty body :=
  match s with
  | 0 => InputAxiom (key i) [] ty false
  | 1 => InputDefinition HintAbbrev (key i) [] ty body InputSafe
  | 2 => InputTheorem (key i) [] ty body
  | 3 => InputOpaque (key i) [] ty body false
  | _ => InputDefinition HintOpaque (key i) [] ty body InputSafe
  end.
Definition status {X} (r:result X) :=
  match r with
  | Decline OutOfFuel => 0 | Accept _ => 1 | Reject TypeMismatch => 3
  | Reject UnknownConstant => 4 | Reject LooseBoundVariable => 5 | _ => 9 end.
Definition raw (r:result bool) :=
  match r with Accept false=>2 | _=>status r end.
Definition observe e g t u f :=
  [f;raw (defeq f e [] g t u);raw (defeq f e [] g u t);
     status (check_defeq f e [] g t u);status (check_defeq f e [] g u t)].
Definition replay budget inputs a t u fuels :=
  match check_declarations budget [] inputs with
  | Accept e => map (observe e (push_binding empty_context a None) t u) fuels
  | _ => [] end.`)

const shapes=[[B]]
for (let n=1;n<=5;n++)
  shapes.push(seq(n).flatMap(i=>shapes[i].flatMap(a=>shapes[n-1-i].map(b=>[a,b]))))
const trees=shapes.flat()
const anchor=id(B)
for (const kind of seq(5)) for (const [j,a] of trees.entries()) {
  const tag=name=>j===0 || (kind===3 && j===trees.length-1) ? name+'_'+kind+'_'+j : ''
  const I=id(a), D=pi(a), self=call(1,I), fixed=call(0,I), bad=call(2,I)
  const e=env(D,op(kind,D),op(kind,a),constant(kind,a,a),constant(kind,D,a))
  const repair=max(3+right(a),1+bill(D,D))
  for (const d of [1,2,7]) {
    const expected=[repair,ok]
    assert.deepEqual(probe(e,nest(0,I,d),I,tag('nested'+d)),Array(4).fill(expected))
  }
  const [lr,rl,fail]=probe(e,self,I,tag('self'))
  assert.deepEqual(lr,[max(6+left(a),2+right(a)),no])
  assert.deepEqual(rl,[max(5+left(a),3+right(a)),no])
  assert.deepEqual(fail,[6+left(a),mismatch])
  assert.ok(Math.abs(lr[0]-rl[0])<=1)
  probe(e,nest(0,self,3),I,tag('wrap'))
  probe(e,bad,I,tag('wrong'))
  probe(e,bad,fixed,tag('concealed'))
  probe(e,fixed,call(3,I),tag('parallel'))
  probe(e,call(0,0),0,tag('local'))
  probe(e,ref(1),I,tag('global'))
  probe(e,call(0,ref(1)),I,tag('argument'))
  probe(e,call(0,1),call(0,ref(7)),tag('errors'))
  probe(e,call(0,ref(7)),call(0,ref(7)),tag('same_bad'))
}
// Vary both codomains independently. The two arguments still meet the
// declared domain, so the only failure can be a type mismatch.
function pair(a,b,label) {
  const e=env(b,op(0,pi(B),a),op(0,pi(B),b))
  const x=call(0,anchor), y=call(1,anchor)
  const costs=probe(e,x,y,label)
  assert.deepEqual(probe(e,x,0),costs)
  probe(e,x,id(b))
  probe(e,ref(0),ref(1))
}
for (const a of trees) for (const b of trees) pair(a,b)
for (const [i,[a,b]] of [[B,B],[B,R(9)],[R(9),L(2)],[[R(8),B],B],
  [L(5),R(7)],[L(32),L(32)],[R(14),R(14)]].entries()) pair(a,b,'codomain_'+i)

// At depth 125 an identity chain contains 255 syntax nodes. The next
// application exceeds the alpha cap even when the two terms coincide.
for (const d of [0,1,2,124,125,126,127,256]) {
  const e=env(B,op(3,pi(B)))
  const t=nest(0,anchor,d)
  const fee=d<=125?[1,ok]:[3,ok]
  const [a,,c]=probe(e,t,t,[125,126].includes(d)?'alpha_'+d:'')
  assert.deepEqual(a,fee)
  assert.deepEqual(c,[max(2,fee[0]),ok])
  if (d) probe(e,t,anchor,d===126?'deep_local':'')
}
// Left spines keep the universe normalizer cheap even for large alpha
// comparisons. The largest right spines are model-only cases.
for (const i of [31,32,63,64,65,96]) for (const a of [L(i),R(i)]) {
  const d=pi(a), e=env(d,op(1,d),op(3,d),op(0,d),op(4,d))
  const I=id(a), x=call(0,I), y=call(1,I)
  const tag=name=>right(a)===1 && i<=64?name+'_'+i:''
  const fee=[max(3+right(a),1+bill(d,d)),ok]
  assert.deepEqual(probe(e,x,y,tag('wide')),Array(4).fill(fee))
  assert.deepEqual(probe(e,nest(1,I,3),I,tag('wide_local')),Array(4).fill(fee))
  probe(e,x,x)
  probe(e,call(2,y),call(3,x))
}
for (const kind of seq(5)) {
  const a=L(2), b=R(3), e=env(pi(a),constant(kind,pi(a),b))
  const x=call(0,id(a)), y=call(0,x)
  // One application has the target type. The second supplies the
  // wrong domain. Unchecked conversion reads the outer result again.
  const [r,,c]=probe(e,x,id(b),'once_'+kind)
  const [p,,q]=probe(e,y,id(b),'twice_'+kind)
  assert.deepEqual(p,r)
  assert.equal(r[1],ok)
  assert.equal(c[1],ok)
  assert.equal(q[1],mismatch)
}
// Test the work distinction in CallEqualWork on the right spine.
// For offset zero the terminal lists are empty. Both recursive calls
// are nevertheless made in this strict model, including at zero fuel.
const rank=a=>a?[rank(a[0]),rank(a[1])]:[1,0]
function visits([x,y],f) {
  if (!f) return [1,0]
  if (!y) return [1,ok]
  const [v,w]=y, [l,a]=visits([x,w],f-1), [r,b]=visits([v,w],f-1)
  return [1+l+r,a&&b]
}
if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{pairs:21226,rounds:204716,rawTrueCheckedReject:1630,
    rawSkew:12142,orderError:325,accepted:2551,controls:106,rows:672})
  for (const a of [...trees,L(64),R(14)]) for (const f of seq(right(a)+3)) {
    const n=right(a)
    assert.deepEqual(visits(rank(a),f),[2**(1+Math.min(f,n))-1,f>n?ok:0])
  }
}
if (!emit) console.log(stats)
