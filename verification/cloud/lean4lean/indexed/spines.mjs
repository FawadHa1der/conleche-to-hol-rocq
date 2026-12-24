// A compositional threshold computation and a fuel-metered interpreter.
// --emit turns selected vectors into LeanPort checks after replay of
// actual declarations. Arrays of operators are ordered outermost first.
import assert from 'node:assert/strict'
const timeout=0,ok=1,no=2,mismatch=3,loose=4
const B=0, dbl=x=>[x,x], id=a=>({a,x:0}), app=(f,x)=>({f,x})
const range=n=>Array.from({length:n},(_,i)=>i), max=Math.max
const comb=(n,left)=>n?(left?[comb(n-1,true),B]:[B,comb(n-1,false)]):B
const R=a=>a?1+R(a[1]):0
const same=(a,b)=>a===b||!!a&&!!b&&same(a[0],b[0])&&same(a[1],b[1])
const size=a=>a?1+size(a[0])+size(a[1]):3
const pass=(s,a)=>({s,a,b:a})
const erase=(s,a,r)=>({s,a,b:dbl(r),r})
const opens=s=>s!==0&&s!==3
function price(a,b) {
  if (!a) return b?5:1
  if (!b) return 4+R(a[0])
  if (size(a)<=256&&same(a,b)) return 1
  return 1+max(price(a[0],b[0]),same(a[0],b[0])?price(a[1],b[1]):0)
}
// Costs here include the public wrapper. Once the operand fails,
// no domain comparisons farther outside can affect the answer.
function charge(a,b,[f,s,t]) {
  if (s!==ok) return [max(2,f),s]
  const n=max(f,1+price(a,t))
  return same(a,t)?[n,ok,b]:[n,mismatch]
}
function analyze(t,g) {
  if (typeof t==='number') return t<g.length?[1,ok,g[t]]:[1,loose]
  if ('a' in t) {
    const [n,s,b]=analyze(t.x,[t.a,...g])
    return s===ok?[max(2,n),s,[t.a,b]]:[max(2,n),s]
  }
  const [n,s,ty]=analyze(t.f,g)
  if (s!==ok) return [n,s]
  const arg=analyze(t.x,g)
  if (!ty) return [max(n,arg[0],arg[1]===ok?5:2),arg[1]===ok?mismatch:arg[1]]
  const r=charge(...ty,arg)
  r[0]=max(r[0],n)
  return r
}
function forecast(ops,t,r) {
  const [n,s,ty]=ops.reduceRight((x,{a,b})=>charge(a,b,x),analyze(t,[]))
  const seed=dbl(r),dest=ops[0].b
  const raw=[1+max(2,R(dest)+1,price(dest,seed)),same(dest,seed)?ok:no]
  const checking=s===ok?[max(n,price(ty,seed)),same(ty,seed)?ok:mismatch]:[n,s]
  const comparing=checking[1]===ok?[max(checking[0],raw[0]),ok]:checking
  return [[n,s],checking,raw,comparing]
}

// Independent evaluator. Count syntax nodes during the bounded
// alpha walk, then descend through the actual products at reduced fuel.
function alpha(a,b) {
  let f=256
  const work=[[a,b]]
  while(work.length) {
    const [x,y]=work.pop()
    if (--f<0) return false
    if (!x||!y) { if (x!==y || (f-=2)<0) return false }
    else work.push([x[1],y[1]],[x[0],y[0]])
  }
  return true
}
const prop=Symbol('Prop')
function fits(t,f) {
  while(t) { --f; t=t[1] }
  return f>0
}
function compare(a,b,f) {
  if (!f) return timeout
  if (a===prop) return f>=4?no:timeout
  if (b===prop) return fits(a,f-2)?no:timeout
  if (alpha(a,b)) return ok
  const d=compare(a?a[0]:prop,b?b[0]:prop,f-1)
  return d===ok?compare(a[1],b[1],f-1):d
}
function evaluate(t,g,f,checked=true) {
  if (!f) return [timeout]
  if (typeof t==='number') return t<g.length?[ok,g[t]]:[loose]
  if ('signature' in t) return [ok,t.signature]
  if (f<2) return [timeout]
  if ('a' in t) {
    const [s,x]=evaluate(t.x,[t.a,...g],f,checked)
    return s===ok?[ok,[t.a,x]]:[s]
  }
  const [s,ty]=evaluate(t.f,g,f,checked)
  if (s!==ok) return [s]
  if (checked) {
    const [u,arg]=evaluate(t.x,g,f)
    if(u!==ok) return [u]
    const cmp=compare(ty?ty[0]:prop,arg,f-1)
    if (cmp!==ok) return [cmp?mismatch:timeout]
  }
  return [ok,ty[1]]
}
function execute(ops,t,r,f) {
  const x=ops.reduceRight((arg,{a,b})=>app({signature:[a,b]},arg),t)
  const [s,ty]=evaluate(x,[],f)
  const test=s!==ok?s:compare(ty,dbl(r),f)
  const hdr=test===no?mismatch:test
  const [got,u]=f?evaluate(x,[],f-1,false):[timeout]
  const cvt=got&&fits(u,f-1)?compare(u,dbl(r),f-1):timeout
  return [s,hdr,cvt,hdr===ok?cvt:hdr]
}

// On chains with an identity seed we also predict WHNF. For arbitrary
// local seeds only ask when the outer operator certainly erases it.
function normal(ops,t,r,f) {
  if (!('a' in Object(t)&&t.x===0)&&!(opens(ops[0].s)&&'r' in ops[0])) return null
  if(f<2) return timeout
  let steps=0
  for (const op of ops) {
    if (steps&&f<3) return timeout
    if (!opens(op.s)) return no
    if (++steps===100000) return timeout
    if ('r' in op) return same(op.r,r)?ok:no
  }
  return same(t.a,r)?ok:no
}
const emit=process.argv.includes('--emit')
function out(x){if(emit) console.log(x)}
out(`From Stdlib Require Import NArith List.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.
Definition arr := EPi NameAnon BDefault.
Definition B := arr (ESort LZero) (EBVar 0).
Definition twice a := arr a a.
Definition lam := ELam NameAnon BDefault.
Definition id a := lam a (EBVar 0).
Definition key (i:nat) := NameNum NameAnon (N.of_nat (100+i)).
Definition edge (i s:nat) ty value :=
  match s with
  | 0=>InputAxiom (key i) [] ty false
  | 1=>InputDefinition HintAbbrev (key i) [] ty value InputSafe
  | 2=>InputTheorem (key i) [] ty value
  | 3=>InputOpaque (key i) [] ty value false
  | _=>InputDefinition HintOpaque (key i) [] ty value InputSafe end.
Definition status {X} (r:result X) :=
  match r with
  | Decline OutOfFuel=>0 | Accept _=>1 | Reject TypeMismatch=>3
  | Reject LooseBoundVariable=>4 | _=>9 end.
Definition bool_status x := if x:bool then 1 else 2.
Definition measure e x r test_whnf f :=
  let y:= id r in
  [f; status (infer f e [] empty_context x);
      status (check f e [] empty_context x (twice r));
      match defeq f e [] empty_context x y with
      | Accept b=>bool_status b | z=>status z end;
      status (check_defeq f e [] empty_context x y)] ++
  if test_whnf:bool then
      [match whnf f e [] empty_context x with
       | Accept v=>bool_status (expr_eqb v y) | z=>status z end]
  else [].
Definition trial inputs (ns:list nat) t r test_whnf fuels :=
  let x:=fold_right (fun i u=>EApp (EConst (key i) []) u) t ns in
  match check_declarations 28 [] inputs with
  | Accept e=>map (measure e x r test_whnf) fuels
  | _=>[] end.`)
const tree=t=>!t?'B':same(...t)?'(twice '+tree(t[0])+')':'(arr '+t.map(tree).join(' ')+')'
const term=t=>typeof t==='number'?'(EBVar '+t+')':
  'a' in t?'(lam '+tree(t.a)+' '+term(t.x)+')':'(EApp '+term(t.f)+' '+term(t.x)+')'
const list=xs=>'['+xs.join(';')+']'
function print(ops,t,r,label,rows) {
  const ds=ops.map(({a,b,r,s},i)=>{
    const value=r===undefined?'(EBVar 0)':'(id '+tree(r)+')'
    return 'edge '+i+' '+s+' '+tree([a,b])+' (lam '+tree(a)+' '+value+')'
  })
  const head='Example '+label+' : trial '+list(ds)+' '+list(range(ops.length))+' '+term(t)+' '+tree(r)
  out(head+' '+(rows[0].length===6)+' '+list(rows.map(row=>row[0]))+' = '+list(rows.map(list))+
    '. Proof. vm_compute. reflexivity. Qed.')
}
const stats={cases:0,rounds:0,inferred:0,public:0,hidden:0,whnfAndRaw:0,controls:0,rows:0}
function test(ops,t,r,label='') {
  const costs=forecast(ops,t,r)
  ++stats.cases
  if (costs[0][1]===ok) ++stats.inferred
  if (costs[3][1]===ok) ++stats.public
  if (costs[2][1]===ok&&costs[3][1]===mismatch) ++stats.hidden
  const rows=[]
  for(const f of range(max(...costs.map(c=>c[0]),3)+2)) {
    ++stats.rounds
    const predicted=costs.map(([n,code])=>f<n?timeout:code)
    assert.deepEqual(execute(ops,t,r,f),predicted)
    const w=normal(ops,t,r,f)
    const row=[f,...predicted]
    if(w!==null) row.push(w)
    rows.push(row)
  }
  if(rows.at(-1)[5]===ok&&costs[2][1]===ok&&costs[3][1]===mismatch) ++stats.whnfAndRaw
  if(label) {
    ++stats.controls
    stats.rows+=rows.length
    if(emit) print(ops,t,r,label,rows)
  }
  return costs
}

const shapes=[[B]]
for(let n=1;n<5;n++) shapes.push(range(n).flatMap(i=>
  shapes[i].flatMap(x=>shapes[n-1-i].map(y=>[x,y]))))
const all=shapes.flat()
for(const [i,a] of all.entries()) for(const [j,b] of all.entries()) for(const s of range(5)) {
  const [A,D]=[dbl(a),dbl(b)], keep=pass(s,A), hide=erase(4,D,b)
  const label=x=>i===0&&j===0||s===4&&i===3&&j===6?x+'_'+i+'_'+j+'_'+s:''
  const good=[hide,erase(2,A,b),keep]
  const bad=[hide,erase(2,a,b),keep]
  const x=test(good,id(a),b,label('connected'))
  const y=test(bad,id(a),b,label('middle'))
  assert.equal(x[3][1],ok)
  assert.equal(y[3][1],mismatch)
  assert.deepEqual(x[2],y[2])
  test([pass(s,D),...bad],id(a),b,label('wrap'))
  test([erase(s,A,b),keep],id(a),b,label('change'))
  test([pass(s,D),keep],id(a),a,label('pure'))
  test(good,id(a),a,label('wrong_header'))
  test(good,0,b,label('loose'))
  test(bad,app(id(a),id(a)),b,label('ill_argument'))
  test(good,app(id(A),id(a)),b,label('redex'))
  test(good,{a:B,x:app(0,0)},b,label('bad_leaf'))
}
for (const [i,a] of [comb(3,true),comb(7,false),comb(31,true),comb(32,true),comb(32,false)].entries()){
  const A=dbl(a), I=pass(4,A)
  for (const depth of [2,5,11]) {
    const ops=range(depth).map(j=>({...I,s:j%2?1:2}))
    const tag=i<4&&depth===2?'wide_'+i:''
    test(ops,id(a),a,tag)
  }
  // The inner unbound variable wins over even a very expensive mismatch.
  const bad=[erase(4,a,B),I]
  assert.deepEqual(test(bad,0,B,i<4?'first_'+i:'')[0],[2,loose])
}
if (!emit) console.log(stats)
if (process.argv.includes('--check')) assert.deepEqual(stats,{
  cases:26470,rounds:221411,inferred:10710,public:8180,hidden:10580,
  whnfAndRaw:9522,controls:68,rows:438
})
