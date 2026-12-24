// The article's bottom, encoded exactly as ArrowControl.bottom.
// Source types are 0 (bottom) or [domain,codomain]. Programs use
// numerical de Bruijn variables, application pairs and lambda objects.
// --check compares threshold predictions and a metered JS evaluator.
// --emit produces direct Rocq controls with no dependency on the proofs.
import assert from 'node:assert/strict'
const B=0, P=Symbol('Prop'), ok=1, loose=2, mismatch=3, unequal=5
const fork=Array.isArray, binder=t=>typeof t==='object'&&!fork(t)
const lam=(a,b)=>({a,b}), id=a=>lam(a,0), self=a=>[id(a),id(a)]
const fixed=a=>[id([a,a]),id(a)]
const left=n=>n ? [left(n-1),B] : B
const right=n=>n ? [B,right(n-1)] : B
const L=a=>fork(a)?1+L(a[0]):0, R=a=>fork(a)?1+R(a[1]):0
const eq=(a,b)=>a===b || fork(a)&&fork(b)&&eq(a[0],b[0])&&eq(a[1],b[1])
const same=(t,u)=>t===u || (fork(t) ? fork(u)&&same(t[0],u[0])&&same(t[1],u[1]) :
  binder(t)&&binder(u)&&eq(t.a,u.a)&&same(t.b,u.b))
const size=a=>fork(a)?1+size(a[0])+size(a[1]):3
const nodes=t=>fork(t)?1+nodes(t[0])+nodes(t[1]):binder(t)?1+size(t.a)+nodes(t.b):1
const max=Math.max

// Predict the first decisive public fuel. A mismatch in a product's
// domain suppresses the codomain comparison. R counts right edges
// above the leaf, which is itself a product.
function bill(a,b) {
  if (size(a)<=256 && eq(a,b)) return 1
  if (a===B) return 5
  if (b===B) return 4+R(a[0])
  return 1+max(bill(a[0],b[0]),eq(a[0],b[0])?bill(a[1],b[1]):0)
}
function infer(g,t) {
  if (typeof t==='number') return t<g.length ? [1,ok,g[t]] : [1,loose]
  if (binder(t)) {
    const [f,c,b]=infer([t.a,...g],t.b)
    return c===ok?[max(f,2),c,[t.a,b]]:[max(f,2),c]
  }
  const [f,c,a]=infer(g,t[0])
  if (c!==ok) return [f,c]
  const [h,d,x]=infer(g,t[1]), n=max(2,f,h)
  if (d!==ok) return [n,d]
  // A function of type bottom has domain Prop. Every source type
  // starts with Pi, so the argument cannot pass this check.
  if (a===B) return [max(n,5),mismatch]
  const threshold=max(n,1+bill(a[0],x))
  return eq(a[0],x)?[threshold,ok,a[1]]:[threshold,mismatch]
}
function check(g,t,a) {
  const [f,c,x]=infer(g,t)
  return c===ok ? [max(2,f,bill(x,a)),eq(x,a)?ok:mismatch] : [max(2,f),c]
}
// For a non-lambda pair missing the alpha shortcut, the proposition
// test first examines the universe of the left inferred type. Calls
// on malformed terms here are restricted to the self-application
// family whose unchecked types are known.
const proof=(a,b)=>1+max(2,1+R(a),bill(a,b))
function raw(t,u,a) {
  if (nodes(t)<=256 && same(t,u)) return 1
  if (binder(t)&&binder(u)) return 1+max(bill(a[0],a[0]),raw(t.b,u.b,a[1]))
  return proof(a,a)
}
function equality(g,t,u) {
  const [f,c,a]=infer(g,t)
  if (c!==ok) return [f,c]
  const [h,d,b]=infer(g,u)
  if (d!==ok) return [max(f,h),d]
  const n=max(f,h,bill(a,b))
  return eq(a,b) ? [max(n,raw(t,u,a)),ok] : [n,mismatch]
}

// Separate metered traversal. Open the bottom binder for comparisons
// with products. Test alpha using a fresh budget at each subtree.
function alpha(x,y,type) {
  let rem=256
  const work=[[x,y,type]]
  while (work.length) {
    const [a,b,ty]=work.pop()
    if (--rem<0) return false
    if (fork(a)) {
      if (!fork(b)) return false
      work.push([a[1],b[1],ty],[a[0],b[0],ty])
    } else if (binder(a)) {
      if (!binder(b)) return false
      work.push([a.b,b.b,false],[a.a,b.a,true])
    } else {
      if (a!==b) return false
      if (ty && a===B && (rem-=2)<0) return false
    }
  }
  return true
}
function reachesZero(a,f) {
  while (fork(a)) {a=a[1];--f}
  return f>0
}
function convert(a,b,f) {
  if (f<=0) return 0
  if (alpha(a,b,true)) return ok
  if (a===P) return f<4?0:mismatch
  if (b===P) return reachesZero(a,f-2)?mismatch:0
  const dom=convert(a===B?P:a[0],b===B?P:b[0],f-1)
  return dom===ok?convert(a[1],b[1],f-1):dom
}
function attempt(g,t,f) {
  if (!f) return [0]
  if (typeof t==='number') return t<g.length ? [ok,g[t]] : [loose]
  if (binder(t)) {
    if (f===1) return [0]
    const [c,b]=attempt([t.a,...g],t.b,f)
    return c===ok?[ok,[t.a,b]]:[c]
  }
  const [c,a]=attempt(g,t[0],f)
  if (c!==ok) return [c]
  if (f===1) return [0]
  const [d,x]=attempt(g,t[1],f)
  if (d!==ok) return [d]
  const result=convert(a===B?P:a[0],x,f-1)
  return result===ok?[ok,a[1]]:[result]
}
function common(t,u,a,f) {
  if (!f) return false
  if (alpha(t,u,false)) return true
  if (binder(t)&&binder(u))
    return convert(t.a,u.a,f-1)===ok && common(t.b,u.b,a[1],f-1)
  return f>=3 && reachesZero(a,f-1) && convert(a,a,f-1)===ok
}
function decide(g,t,u,f) {
  const [c,a]=attempt(g,t,f)
  if (c!==ok) return c
  const [d,b]=attempt(g,u,f)
  if (d!==ok) return d
  const r=convert(a,b,f)
  return r===ok?(common(t,u,a,f)?ok:0):r
}

// Weak-head evaluation for scoped inputs with assumption slots.
// A spine consumes the whole syntactic prefix of lambdas in one batch.
function instantiate(t,vs,d=0) {
  if (binder(t)) return lam(t.a,instantiate(t.b,vs,d+1))
  if (fork(t)) return t.map(s=>instantiate(s,vs,d))
  if (t<d) return t
  if (t>=d+vs.length) return t-vs.length
  return lift(vs[t-d],d)
}
function lift(t,n,d=0) {
  if (binder(t)) return lam(t.a,lift(t.b,n,d+1))
  if (fork(t)) return t.map(s=>lift(s,n,d))
  return t<d?t:t+n
}
function whnf(t,f) {
  while (f-- > 0) {
    if (!fork(t)) return t
    const args=[]
    let h=t
    while (fork(h)) {args.unshift(h[1]); h=h[0]}
    if (!binder(h)) return f?t:undefined
    const values=[]
    while (args.length && binder(h)) {values.unshift(args.shift());h=h.b}
    t=args.reduce((v,x)=>[v,x],instantiate(h,values))
  }
}
const I=id(B), D=lam(B,[0,0]), omega=[D,D], pick=i=>lam(B,lam(B,i))
const discard=[[pick(1),I],omega], fst=[[pick(1),I],D], snd=[[pick(0),I],D]
const article=[[[B,B],B],[B,[B,B]]]
const nest=(d,i)=>d?lam(B,nest(d-1,i+1)):i
const branches=[B,left(1),left(3),right(3),right(4),right(6),article,[right(4),left(2)]]
const shapes=[[B]]
for (let n=1;n<=6;++n) {
  const row=[]
  for (let i=0;i<n;++i) for (const a of shapes[i]) for (const b of shapes[n-1-i])
    row.push([a,b])
  shapes.push(row)
}

function experiment() {
  const stats={comparisons:0,programs:0,tests:0,accepted:0,loose:0,mismatch:0,rawDelta:[0,0,0]}
  for (const a of shapes.flat()) {
    assert.equal(bill(a,[a,a]),5+L(a))
    assert.equal(bill([a,a],a),4+L(a))
    assert.deepEqual(infer([],self(a)),[6+L(a),mismatch])
    assert.deepEqual(infer([],fixed(a)),[1+bill([a,a],[a,a]),ok,[a,a]])
    assert.deepEqual(whnf(self(a),2),id(a))
    assert.deepEqual(whnf(fixed(a),2),id(a))
    // In self vs identity order, unchecked inference returns a and
    // a -> a. A raw negative answer may precede or follow the
    // checked rejection, even with identical weak-head results.
    const x=proof(a,[a,a]), y=proof([a,a],a)
    assert.equal(x,max(6+L(a),2+R(a)))
    assert.equal(y,max(5+L(a),3+R(a)))
    ++stats.rawDelta[1+y-x] // reverse minus forward cost in [-1,0,1]
    for (const b of shapes.flat()) {
      ++stats.comparisons
      const n=bill(a,b)
      for (let f=0;f<=n+1;++f)
        assert.equal(convert(a,b,f),f<n?0:eq(a,b)?ok:mismatch)
    }
  }
  function test(g,t,u) {
    const [f,c]=equality(g,t,u)
    ++stats.programs
    if (c===ok) ++stats.accepted
    else if (c===loose) ++stats.loose
    else ++stats.mismatch
    const [n,d,a]=infer(g,t)
    const header=g.length?g[stats.programs%g.length]:article
    const [m,candidate]=check(g,t,header)
    for (let k=0;k<=max(f,n,m)+1;++k) {
      ++stats.tests
      assert.equal(decide(g,t,u,k),k<f?0:c)
      const [j,v]=attempt(g,t,k)
      assert.equal(j,k<n?0:d)
      if (j===ok) assert.ok(eq(a,v))
      const result=k<2?0:j===ok?convert(v,header,k):j
      assert.equal(result,k<m?0:candidate)
    }
  }
  const terms=[0,1,2,I,id([B,B]),self(B),fixed(B),D,omega,fst,snd,discard,[0,1],[1,0],
    [0,2],lam(B,1),lam(B,[1,0]),lam(article,1),[I,0],[0,I]]
  for (const a of branches) for (const b of branches)
    for (const t of terms) for (const u of terms) test([a,b],t,u)
  for (const d of [0,1,2,3,30,31,32,62,63,64,65,100]) {
    test([],fixed(left(d)),id(left(d)))
    test([],fixed(right(d)),id(right(d)))
    test([B,B],nest(d,0),nest(d,1))
    test([B,B],nest(d,0),nest(d,0))
  }
  for (const [t,u] of [[fst,I],[snd,D],[discard,I]]) {
    assert.equal(whnf(t,1),undefined)
    assert.deepEqual(whnf(t,2),u)
  }
  for (let n=0;n<=40;++n) assert.equal(whnf(omega,n),undefined)
  return stats
}

const prelude=`From Stdlib Require Import List Bool.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import BodyChecks.
(* Exactly ArrowControl.bottom, also in environments without that module. *)
Definition bottom (_:nat) := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Import ListNotations.
Definition P := ESort LZero.
Definition O0 := bottom 0.
Definition pi := EPi NameAnon BDefault.
Definition fn := ELam NameAnon BDefault.
Definition ctx (tys:list expr) := fold_right (fun a g => push_binding g a None) empty_context tys.
Definition status {A} (x:result A) :=
  match x with
  | Decline OutOfFuel => 0 | Accept _ => 1 | Reject LooseBoundVariable => 2
  | Reject TypeMismatch => 3 | Reject ExpectedPi => 4 | _ => 9 end.
Definition raw_status (x:result bool) :=
  match x with Accept false => 5 | _ => status x end.
Definition typed_as a (r:result expr) :=
  match r with Accept e => if expr_eqb e a then 1 else 8 | _ => status r end.
Definition readings f (p:nat -> nat) := [p (f-1); p f; p (f+1)].
Fixpoint leftTree n := match n with 0 => O0 | S k => pi (leftTree k) O0 end.
Definition identAt a := fn a (EBVar 0).
Definition byTree a :=
  let x := identAt a in
  let y := EApp x x in
  let z := EApp (identAt (pi a a)) x in
  ((fun f=> status (infer f [] [] empty_context y)),
   (fun f=> raw_status (defeq f [] [] empty_context y x)),
   (fun f=> raw_status (defeq f [] [] empty_context x y)),
   (fun f=> status (check_defeq f [] [] empty_context z x)),
   (fun f=> typed_as x (whnf f [] [] empty_context y)),
   (fun f=> typed_as x (whnf f [] [] empty_context z))).
Definition adjacent (f:nat) (p:nat -> nat) (code:nat) :=
  match readings f p with
  | [0;x;y] => Nat.eqb x code && Nat.eqb y code
  | _ => false
  end.
Definition confirms (data:expr * nat * nat * nat * nat) :=
  let '(a,i,p,q,r) := data in
  let '(inferred,forward,backward,repaired,first,second) := byTree a in
  adjacent i inferred 3 && adjacent p forward 5 && adjacent q backward 5 &&
  adjacent r repaired 1 && adjacent 2 first 1 && adjacent 2 second 1.`

const ty=a=>a===B?'O0' : L(a)>=30 && size(a)===4*L(a)+3 ? '(leftTree '+L(a)+')' :
  '(pi '+ty(a[0])+' '+ty(a[1])+')'
const tm=t=>typeof t==='number'?'(EBVar '+t+')':fork(t)?
  '(EApp '+tm(t[0])+' '+tm(t[1])+')':'(fn '+ty(t.a)+' '+tm(t.b)+')'
const ctx=g=>'(ctx ['+g.map(ty).join(';')+'])'

function controls(emit) {
  // All 197 trees through six forks fit the alpha shortcut together
  // with their doubled type, so retagging costs exactly 3 + R(a).
  const trees=shapes.flat()
  if (emit) {
    console.log(prelude)
    const data=trees.map(a=>[ty(a),6+L(a),max(6+L(a),2+R(a)),
      max(5+L(a),3+R(a)),3+R(a)])
    console.log('Example trees : forallb confirms [\n '+
      data.map(row=>'('+row.join(',')+')').join(';\n ')+'] = true.')
    console.log('Proof. vm_compute. reflexivity. Qed.')
  }
  const counts={treeTriples:6*trees.length,types:0,infer:0,check:0,equality:0,raw:0,admit:0,whnf:0}
  function add(tag,call,[f,c]) {
    const i=++counts[tag]
    if (emit) console.log('Example '+tag+'_'+i+' : readings '+f+
      ' (fun n => '+call+') = [0;'+c+';'+c+']. Proof. vm_compute. reflexivity. Qed.')
  }
  // Repeat selected controls after installing the seven-action history.
  for (const env of ['[]','ds']) {
    const run=(f,g)=>f+' n '+env+' [] '+ctx(g)+' '
    const as=(x,p)=>'typed_as '+x+' ('+p+')'
    const stat=p=>'status ('+p+')'
    const direct=(g,x,y)=>'raw_status ('+run('defeq',g)+x+' '+y+')'
    for (const a of branches) {
      add('types',direct([],'P',ty(a)),[4,unequal])
      add('types',direct([],ty(a),'P'),[3+R(a),unequal])
      add('types',direct([],ty(a),'O0'),[bill(a,B),a===B?ok:unequal])
    }
    // Size is 4 * forks + 3, so the first alpha miss is at 64.
    for (const a of [left(63),left(64),left(65)]) {
      add('types',direct([],ty(a),ty(a)),[bill(a,a),ok])
    }
    for (const a of [right(6),article,left(6)]) {
      const t=self(a), u=id(a)
      add('raw',direct([],tm(t),tm(u)),[proof(a,[a,a]),unequal])
      add('raw',direct([],tm(u),tm(t)),[proof([a,a],a),unequal])
    }
    for (const [g,t,b] of [
      [[],I,B],[[],I,article],[[],I,right(8)],[[],D,article],[[],omega,B],[[],self(B),B],
      [[],fixed(B),[B,B]],[[],fst,[B,B]],[[],snd,[B,B]],[[],discard,[B,B]],
      [[B],[0,0],B],[[B],[0,2],B],[[B],[[0,0],2],B], [[],2,B],
      [[B,[B,B]],[1,0],B],[[article],[0,id(B)],B],
      [[],fixed(left(31)),[left(31),left(31)]],[[],fixed(left(32)),[left(32),left(32)]]
    ]) {
      const s=infer(g,t), q=check(g,t,b)
      add('infer',as(ty(s[2]??B),run('infer',g)+tm(t)),s)
      add('check',stat(run('check',g)+tm(t)+' '+ty(b)),q)
      if (!g.length && t!==2)
        add('admit',stat('admit n '+env+' (InputTheorem fresh [] '+ty(b)+' '+tm(t)+')'),
          [max(1+R(b),q[0]),q[1]])
    }
    for (const [g,t,u] of [
      [[],self(B),I],[[],I,self(B)],[[],self(B),self(B)],[[],self(B),2],[[],2,self(B)],
      [[],I,fixed(B)], [[],D,D], [[],omega,omega], [[B,B],0,1],
      [[B,B],nest(4,0),nest(4,1)], [[right(8),right(8)],0,1],
      [[B,article],0,1],[[B,article],1,0],
      [[],id(left(62)),id(left(62))], [[],id(left(63)),id(left(63))],
      [[],id(left(64)),id(left(64))]
    ]) {
      const s=equality(g,t,u)
      add('equality',stat(run('check_defeq',g)+tm(t)+' '+tm(u)),s)
      if (s[1]===ok || alpha(t,u,false))
        add('raw',direct(g,tm(t),tm(u)),[s[1]===ok?raw(t,u,infer(g,t)[2]):1,ok])
    }
    for (const [g,t,u,f] of [
      [[],fst,I,2],[[],snd,D,2],[[],discard,I,2],[[B],[0,0],[0,0],2],
      [[B],[[pick(1),0],D],0,2],[[B],[lam(B,lam(B,1)),0],lam(B,1),2]
    ]) {
      assert.equal(whnf(t,f-1),undefined)
      assert.deepEqual(whnf(t,f),u)
      add('whnf',as(tm(u),run('whnf',g)+tm(t)),[f,ok])
    }
    if (emit) console.log('Example loop_'+(env==='ds'?'after':'before')+
      ' : map (fun n => status ('+run('whnf',[])+tm(omega)+')) (seq 0 41) = repeat 0 41.'+
      ' Proof. vm_compute. reflexivity. Qed.')
  }
  return {counts,calls:3*Object.values(counts).reduce((a,b)=>a+b)+82}
}
const emit=process.argv.includes('--emit')
const stats=controls(emit)
if (!emit) {
  const totals=experiment()
  if (process.argv.includes('--check')) {
    assert.deepEqual(stats,{counts:{treeTriples:1182,types:54,infer:36,check:36,
      equality:32,raw:32,admit:24,whnf:12},calls:4306})
    assert.deepEqual(totals,{comparisons:38809,programs:25648,tests:193746,
      accepted:918,loose:3556,mismatch:21174,rawDelta:[177,14,6]})
  }
  console.log({totals,...stats})
}
