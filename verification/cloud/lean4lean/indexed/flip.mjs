// Acceptance only. Compare graphs of public equality at a fixed fuel,
// using a metered checker independent of the threshold computation.
// Keys serialize the emitted syntax after labelling atoms by parity.
import assert from 'node:assert/strict'

const leaf=i=>({kind:'leaf',bit:i%2,key:String(i%2),size:9})
const arr=(x,y)=>({kind:'arr',x,y,key:'('+x.key+'>'+y.key+')',size:1+x.size+y.size})
const ref=i=>({kind:'ref',i,key:'#'+i+';',size:1})
const lam=(a,b)=>({kind:'lam',a,b,key:'λ'+a.key+b.key,size:1+a.size+b.size})
const app=(g,v)=>({kind:'app',g,v,key:'@'+g.key+v.key,size:1+g.size+v.size})
const wrap=(a,x)=>app(lam(a,ref(0)),x)
const p=leaf(0), q=leaf(1), alias=leaf(2)
function nest(n,x,step) {
  while (n-->0) x=step(x)
  return x
}
const tower=(n,a)=>nest(n,a,b=>arr(a,b))
const slot=(n,i,a)=>nest(n,ref(n+i),b=>lam(a,b))
const choose=(n,i,a)=>lam(a,lam(a,slot(n,i,a)))
function fork(f,closed,a) {
  const n=f-1, type=tower(n,a)
  const endpoint=i=>closed?choose(n-2,i,a):slot(n,i,a)
  const t=endpoint(0), v=endpoint(1)
  return {g:closed?[]:[a,a,type],t,u:closed?wrap(type,t):ref(2),v}
}

function typeAt(f,a,b) {
  if (!f || a.key!==b.key) return false
  if (a.size<=256) return true
  return typeAt(f-1,a.x,b.x)&&typeAt(f-1,a.y,b.y)
}
function infer(f,g,t) {
  if (!f) return
  if (t.kind==='ref') return g[t.i]
  if (f<2) return
  if (t.kind==='lam') {
    const b=infer(f,[t.a,...g],t.b)
    return b&&arr(t.a,b)
  }
  const fn=infer(f,g,t.g)
  if (fn?.kind!=='arr') return
  const arg=infer(f,g,t.v)
  if (arg && typeAt(f-1,fn.x,arg)) return fn.y
}
function irrelevant(f,a) {
  if (f<2 || !typeAt(f,a,a)) return false
  while (a.kind==='arr') {
    if (!f--) return false
    a=a.y
  }
  return true
}
function raw(f,a,x,y) {
  if (!f) return false
  if (x.size<=256 && x.key===y.key) return true
  if (x.kind==='lam' && y.kind==='lam')
    return typeAt(f-1,x.a,y.a) && raw(f-1,a.y,x.b,y.b)
  return irrelevant(f-1,a)
}
function success(f,g,x,y) {
  const a=infer(f,g,x), b=infer(f,g,y)
  return !!(a && b && typeAt(f,a,b) && raw(f,a,x,y))
}

// Try paying for the generic route at the earliest affordable
// position. An identity there should realize a two-leg path.
function bridge(f,a,x,y) {
  if (f && x.size<=256 && x.key===y.key) return x
  if (irrelevant(f-1,a)) return wrap(a,x)
  if (x.kind!=='lam'||y.kind!=='lam'||!typeAt(f-1,x.a,y.a)) return
  const inner=bridge(f-1,a.y,x.b,y.b)
  if (inner) return lam(x.a,inner)
}
function programs(g,size) {
  if (size===1) return Array.from({length:g.length+1},(_,i)=>ref(i))
  const out=[]
  for (const a of [p,alias,q,arr(p,p)])
    for (const b of programs([a,...g],size-1)) out.push(lam(a,b))
  for (let n=1;n<size-1;n++)
    for (const x of programs(g,n))
      for (const y of programs(g,size-1-n)) out.push(app(x,y))
  return out
}

function sample(g) {
  const ts=[1,2,3,4].flatMap(k=>programs(g,k))
  for (const t of [...ts]) {
    const a=infer(128,g,t)
    if (a) ts.push(wrap(a,t))
  }
  return ts
}

// A large left domain can block placing the mixed call at the root.
// Pushing it under one binder fits the smaller budget.
function nested(f,a) {
  const {t,u,v}=fork(f-1,true,a)
  const x=nest(f+22,a,x=>arr(x,a))
  assert.equal(cost(x),f-1)
  return {g:[],t:lam(x,t),u:lam(x,u),v:lam(x,v)}
}

// Large ordinary body. Reversing the two legs gives a cycle where
// direct reflexivity still requires two extra fuel units.
function diagonal(f,a) {
  const b=nest(22,ref(0),t=>wrap(a,t))
  assert.ok(b.size>256)
  const t=nest(f-1,b,v=>lam(a,v))
  return {g:[],t,u:wrap(tower(f-1,a),t),v:t}
}

// Any successful first leg must traverse the n leading lambdas
// of these endpoints. At every such position the outer fallback
// exceeds the available fuel by exactly one.
function buried(f,a) {
  const {t,u,v}=nested(4,a)
  const lift=x=>nest(f-4,x,b=>lam(a,b))
  return {g:[],t:lift(t),u:lift(u),v:lift(v)}
}
function prefix(x) {
  let n=0
  while (x.kind==='lam') { ++n; x=x.b }
  return n
}
function shallow(a,t,k) {
  if (!k) return wrap(a,t)
  return lam(t.a,shallow(a.y,t.b,k-1))
}

function cost(a) {
  return a.size<=256 ? 1 : 1+Math.max(cost(a.x),cost(a.y))
}
function tariff(a,x,y) {
  if (x.size<=256 && x.key===y.key) return 1
  let r=0
  for (let t=a;t.kind==='arr';t=t.y) r++
  const fallback=1+Math.max(2,r,cost(a))
  if (x.kind==='lam' && y.kind==='lam')
    return Math.min(fallback,1+Math.max(cost(a.x),tariff(a.y,x.b,y.b)))
  return fallback
}

function census() {
  const s={programs:0,graphs:0,ordered:0,successes:0,connected:0,
           extraOne:0,extraTwo:0,bridges:0,missing:0,tooShallow:0,sharp:0}
  // For each inferred type, find the full positive-length transitive
  // closure at f in the finite graph. Use directed calls first, then
  // union connected pairs after establishing symmetry.
  function graph(f,g,ts) {
    const n=ts.length, roots=ts.map((_,i)=>i)
    function root(i){while(i!==roots[i]) i=roots[i];return i}
    const edges=ts.map(x=>ts.map(y=>success(f,g,x,y)))
    ++s.graphs
    for (let i=0;i<n;i++) for (let j=0;j<n;j++) {
      ++s.ordered
      assert.equal(edges[i][j],edges[j][i])
      if (!edges[i][j]) continue
      ++s.successes
      if (f<3) assert.equal(ts[i].key,ts[j].key)
      roots[root(i)]=root(j)
    }
    for (let i=0;i<n;i++) for (let j=0;j<n;j++) {
      const x=ts[i], y=ts[j], a=infer(f,g,x), b=infer(f,g,y)
      const connected=root(i)===root(j)&&edges[i].some(Boolean)
      const predicted=!!(a && b && cost(a)<=f && tariff(a,x,y)<=f)
      if (connected) {
        ++s.connected
        assert.ok(predicted)
      }
      if (!predicted) continue
      // A finite graph can omit all the realizing intermediates.
      // Test the constructive bridge even for these missing pairs.
      if (!connected) ++s.missing
      const u=bridge(f,a,x,y)
      assert.ok(u && success(f,g,x,u) && success(f,g,u,y))
      ++s.bridges
      if (edges[i][j]) continue
      assert.ok(f>=3)
      if (success(f+1,g,x,y)) ++s.extraOne
      else ++s.extraTwo
      assert.ok(success(f+2,g,x,y))
    }
  }
  function run(g,ts,fuels) {
    s.programs+=ts.length
    const groups=new Map()
    for (const t of ts) {
      const key=infer(128,g,t)?.key
      if (key===undefined) continue
      if (!groups.has(key)) groups.set(key,[])
      groups.get(key).push(t)
    }
    for (const f of fuels)
      for (const group of groups.values()) graph(f,g,group)
  }
  for (const g of [[],[p,alias],[p,q,arr(p,p),arr(q,p)]])
    run(g,sample(g),[0,1,2,3,4,5,6,7])
  for (let f=3;f<=48;f++) for (const closed of [false,true]) {
    const {g,t,u,v}=fork(f,closed,leaf(f))
    assert.ok(success(f,g,t,u) && success(f,g,u,v))
    assert.ok(!success(f-1,g,t,u) && !success(f-1,g,u,v))
    assert.ok(!success(f,g,t,v) && !success(f+1,g,t,v) && success(f+2,g,t,v))
    ++s.sharp
    run(g,[t,u,v],[f-1,f,f+1,f+2])
    run(g,[t,v],[f])
  }
  for (const make of [nested,diagonal,buried]) for (let f=4;f<=18;f++) {
    const {g,t,u,v}=make(f,p)
    assert.ok(success(f,g,t,u) && success(f,g,u,v))
    assert.ok(!success(f,g,t,v) && !success(f+1,g,t,v) && success(f+2,g,t,v))
    if (make===buried) {
      const a=infer(f,g,t)
      assert.equal(prefix(u),f-3)
      assert.equal(prefix(bridge(f,a,t,v)),f-3)
      for(let k=0;k<f-3;k++) {
        const inserted=shallow(a,t,k)
        assert.equal(prefix(inserted),k)
        assert.equal(success(f,g,t,inserted),false)
        ++s.tooShallow
      }
    }
    if (make===nested) {
      const outer=wrap(infer(f,g,t),t)
      assert.ok(!success(f,g,t,outer) && success(f+1,g,t,outer))
    }
    ++s.sharp
    run(g,[t,u,v],[f-1,f,f+1,f+2])
  }
  return s
}

const paint=a=>a.kind==='leaf' ? (a.bit?'yes':'no') : '(pi '+paint(a.x)+' '+paint(a.y)+')'
const body=x=>x.kind==='ref' ? '(EBVar '+x.i+')' : x.kind==='lam' ?
  '(fn '+paint(x.a)+' '+body(x.b)+')' : '(EApp '+body(x.g)+' '+body(x.v)+')'
const cases=[
  ...[3,4,5,8,12,15].flatMap(f=>[false,true].map(closed=>
    ({...fork(f,closed,leaf(f)),f,closed}))),
  ...[4,6,8].map(f=>({...nested(f,p),f})),
  ...[5,10,15].map(f=>({...buried(f,p),f,blocked:true})),
  ...[3,4,8].map(f=>({...diagonal(f,p),f}))
]
function emit() {
  console.log(`From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import SwitchKey BodyChecks.
Import ListNotations.
Definition no := tag_type false.
Definition yes := tag_type true.
Definition pi := EPi NameAnon BDefault.
Definition fn := ELam NameAnon BDefault.
Definition ctx (tys:list expr) := fold_right (fun a g => push_binding g a None) empty_context tys.
Definition result_at f g t u :=
  match check_defeq f ds [] g t u with
  | Decline OutOfFuel => 0 | Accept _ => 1 | _ => 2 end.
Definition low g t u := [result_at 0 g t u; result_at 1 g t u; result_at 2 g t u].
Example boundary :
  [low (ctx [no]) (EBVar 0) (EBVar 0);
   low (ctx [no;no]) (EBVar 0) (EBVar 1);
   low (ctx []) (fn no (EBVar 0)) (fn no (EBVar 0))] =
  [[0;1;1];[0;0;0];[0;0;1]]. Proof. vm_compute. reflexivity. Qed.
Definition path f g t u v :=
  [result_at (f-1) g t u; result_at f g t u; result_at f g u t;
   result_at f g u v; result_at f g v u; result_at f g t v;
   result_at (f+1) g t v; result_at (f+2) g t v].`)
  cases.forEach(({f,g,t,u,v,closed,blocked},i)=>{
    console.log(`Definition t${i} := ${body(t)}.
Definition u${i} := ${body(u)}.
Definition v${i} := ${body(v)}.
Example check${i} : path ${f} (ctx [${g.map(paint).join(';')}]) t${i} u${i} v${i} =
  [0;1;1;1;1;0;0;1]. Proof. vm_compute. reflexivity. Qed.`)
    if (blocked) {
      const short=shallow(infer(f,g,t),t,f-4)
      assert.ok(!success(f,g,t,short) && success(f+1,g,t,short))
      console.log(`Definition short${i} := ${body(short)}.
Example blocked${i} : [result_at ${f} (ctx []) t${i} short${i};
  result_at ${f+1} (ctx []) t${i} short${i}] = [0;1].
Proof. vm_compute. reflexivity. Qed.`)
    }
    if (closed) console.log(`Example reduce${i} : whnf 2 ds [] empty_context u${i} = Accept t${i}.
Proof. vm_compute. reflexivity. Qed.`)
  })
}

if (process.argv.includes('--emit')) emit()
else {
  const stats={...census(),checkedCalls:9+8*cases.length+2*cases.filter(c=>c.blocked).length,whnfCalls:cases.filter(c=>c.closed).length}
  if (process.argv.includes('--check')) assert.deepEqual(stats,{
    programs:3897,graphs:2936,ordered:372724,successes:192678,connected:206050,
    extraOne:7506,extraTwo:6050,bridges:206234,missing:184,tooShallow:120,sharp:137,
    checkedCalls:183,whnfCalls:6
  })
  console.log(stats)
}
