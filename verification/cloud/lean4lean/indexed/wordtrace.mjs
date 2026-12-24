// Finite controls for the two SpineTrap histories and locally scoped seeds.
// --check compares a direct beta/delta evaluator against an independent
// local closure machine plus the proposed word rule. --emit produces Rocq
// examples with explicit expected expressions and public LeanPort calls.
import assert from 'node:assert/strict'
const emit=process.argv.includes('--emit')
const range=n=>Array.from({length:n},(_,i)=>i)
const lam=(a,x)=>({a,x}), app=(f,x)=>[f,x], id=a=>lam(a,0)
const pair=(x,y)=>'('+x+'>'+y+')', D=x=>pair(x,x)
const B='b', C=D(B), A=pair(B,C), T=D(A)
const isApp=Array.isArray
const isLam=t=>typeof t==='object'&&!isApp(t)
const env=good=>({I:id(T),M:lam(good?T:A,id(A)),O:lam(T,id(A))})
const normalRounds=100000, eagerRounds=1000000

// Local-only evaluator. Quote suspended arguments with de Bruijn levels
// to preserve free slots below lambdas. A visible lambda block is consumed
// before any new lambda exposed by an argument can take effect.
const free=[{level:-1},{level:-2}]
function force(c) {
  while(typeof c.t==='number') c=c.e[c.t]
  return c
}
function quote(c,k=0) {
  const {t,e,level}=force(c)
  if(level!==undefined) return k-1-level
  if(isApp(t)) return t.map(u=>quote({t:u,e},k))
  return lam(t.a,quote({t:t.x,e:[{level:k},...e]},k+1))
}
function local(t,f) {
  let c={t,e:free}
  const stack=[]
  while(f-->0) {
    c=force(c)
    while(isApp(c.t)) {
      stack.push({t:c.t[1],e:c.e})
      c=force({t:c.t[0],e:c.e})
    }
    if(!stack.length) return quote(c)
    if(!f) return null
    if('level' in c) return stack.reduceRight((x,u)=>app(x,quote(u)),quote(c))
    do c={t:c.t.x,e:[stack.pop(),...c.e]}
    while(stack.length&&isLam(c.t))
  }
  return null
}
function rule(w,t,f,rounds) {
  if(!w.length) return local(t,f)
  const stop=w.search(/[MO]/), h=stop<0?w.length:stop+1
  if(f<1+Math.min(2,h)||h>=rounds) return null
  return stop<0?local(t,f-1):id(A)
}

// Direct run on the entire expression. Terms have closed annotations.
// Use simultaneous capture-avoiding substitution, without the local
// machine's environments, and restart at the original depth after delta.
function lift(t,n,k=0) {
  if(!n) return t
  if(isApp(t)) return t.map(u=>lift(u,n,k))
  if(isLam(t)) return lam(t.a,lift(t.x,n,k+1))
  return typeof t==='number'&&t>=k?t+n:t
}
function inst(t,args,k=0) {
  if(isApp(t)) return t.map(u=>inst(u,args,k))
  if(isLam(t)) return lam(t.a,inst(t.x,args,k+1))
  if(typeof t!=='number'||t<k) return t
  return t-k<args.length?lift(args[t-k],k):t-args.length
}
function core(t,f) {
  while(f-->0) {
    if(!isApp(t)) return t
    if(!f) return null
    const args=[]
    let head=t
    while(isApp(head)) { args.push(head[1]); head=head[0] }
    if(!isLam(head)) return t
    const block=[]
    while(args.length&&isLam(head)) { block.unshift(args.pop()); head=head.x }
    t=inst(head,block)
    while(args.length) t=app(t,args.pop())
  }
  return null
}
function execute(w,t,good,f,rounds) {
  const table=env(good)
  for(let j=w.length-1;j>=0;j--) t=app(w[j],t)
  while(rounds-->0) {
    t=core(t,f)
    if(!isApp(t)||typeof t[0]!=='string') return t
    t=app(table[t[0]],t[1])
  }
  return null
}

// The generated declarations use exactly the names, headers, bodies,
// and admission order of SpineTrap.inputs, with b = B -> (B -> B).
const print=s=>{if(emit) console.log(s)}
print(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition arr := EPi NameAnon BDefault.
Definition C := arr B B.
Definition A := arr B C.
Definition T := arr A A.
Definition lam := ELam NameAnon BDefault.
Definition seed := lam A (EBVar 0).
Definition key (n:N) := NameNum NameAnon n.
Definition def n a b := InputDefinition HintOpaque (key n) [] a b InputSafe.
Definition inputs (good:bool) :=
  let a:=if good then T else A in
  [def 80%N (arr T T) (lam T (EBVar 0));
   def 81%N (arr a T) (lam a seed);
   def 82%N (arr T T) (lam T seed)].
Definition g := push_binding (push_binding empty_context C None) B None.
Definition observe good ns t :=
  match check_declarations 32 [] (inputs good) with
  | Accept e =>
    let x:=fold_right (fun n u=>EApp (EConst (key n) []) u) t ns in
    map (fun f=>whnf f e [] g x) (seq 0 8)
  | _=>[] end.`)
const rocq=t=>typeof t==='number'?'(EBVar '+t+')':isApp(t)?
  '(EApp '+rocq(t[0])+' '+rocq(t[1])+')':
  '(lam '+({[A]:'A',[B]:'B',[T]:'T',[C]:'C'})[t.a]+' '+rocq(t.x)+')'
const list=xs=>'['+xs.join(';')+']'
function example(good,w,t,rows,label) {
  const ns=list([...w].map(i=>({I:'80%N',M:'81%N',O:'82%N'})[i]))
  const expect=list(rows.map(x=>x===null?'Decline OutOfFuel':'Accept '+rocq(x)))
  print('Example '+label+'_'+good+'_'+(w||'empty')+' : observe '+good+' '+ns+' '+rocq(t)+
    ' = '+expect+'. Proof. vm_compute. reflexivity. Qed.')
}
function* scoped(n,k) {
  if(n===1) yield* range(k)
  else {
    for(const u of scoped(n-1,k+1)) for(const a of [B,C]) yield lam(a,u)
    for(let p=1;p<n-1;p++) for(const u of scoped(p,k))
      for(const v of scoped(n-1-p,k)) yield app(u,v)
  }
}
function* words(n,p='') {
  yield p
  if(n) for(const c of 'IMO') yield* words(n-1,p+c)
}
const delta=lam(B,app(0,0)), omega=app(delta,delta)
const seeds={
  omega,
  neutral:app(app(1,0),omega),
  held:lam(A,omega),
  capture:app(lam(C,lam(T,1)),0),
  batch:app(app(lam(B,lam(C,app(1,0))),id(T)),1),
  exposed:app(app(id(A),id(C)),id(T)),
  erase:app(lam(B,id(C)),omega),
  deep:range(5).reduce(t=>app(id(B),t),id(T))
}
assert.deepEqual(local(seeds.capture,2),lam(T,1))
assert.deepEqual(local(seeds.batch,3),1)
assert.equal(local(seeds.exposed,2),null)
assert.deepEqual(local(seeds.exposed,3),id(T))
assert.equal(local(omega,64),null)
// Witnesses against three tempting simplifications. I does cost a
// depth unit, further I's spend rounds, and M need not force omega.
for(const good of [false,true]) {
  const run=(w,t,f)=>execute(w,t,good,f,normalRounds)
  assert.deepEqual(run('',seeds.exposed,3),id(T))
  assert.equal(run('I',seeds.exposed,3),null)
  assert.deepEqual(run('IIIIII',seeds.exposed,4),id(T))
  assert.equal(run('IIIIII',seeds.exposed,3),null)
  assert.equal(run('I',omega,64),null)
  assert.deepEqual(run('M',omega,2),id(A))
  assert.equal(run('IM',omega,2),null)
  assert.deepEqual(run('IM',omega,3),id(A))
}
const stats={scoped:0,words:0,rows:0,accepted:0,examples:0,emittedRows:0,caps:0}
function test(w,t,label='') {
  const rows=range(8).map(f=>rule(w,t,f,normalRounds))
  for(const good of [false,true]) {
    for(const [f,x] of rows.entries()) {
      assert.deepEqual(execute(w,t,good,f,normalRounds),x)
      stats.rows++
      if(x!==null) stats.accepted++
    }
    if(label) {
      example(good,w,t,rows,label)
      stats.examples++
      stats.emittedRows+=rows.length
    }
  }
}
const suite=range(5).flatMap(i=>[...scoped(i+1,2)])
stats.scoped=suite.length
for(const w of words(3)) {
  stats.words++
  for(const t of suite) test(w,t)
}
for(const [label,t] of Object.entries(seeds))
  for(const w of ['', 'I', 'II', 'IIIIII','M','OI','IM','IOMI','IIIMIO']) test(w,t,label)

// These boundary cases are JavaScript-only. The eraser may have an
// arbitrarily tall dead suffix. It uses a delta round of its own.
if (!emit) {
  for(const cap of [normalRounds,eagerRounds]) {
    for(const h of [cap-1,cap,cap+1]) {
      const i='I'.repeat(h)
      for(const [w,t,expect] of [
        [i,seeds.exposed,h<cap?id(T):null],
        [i.slice(1)+'MIIII',omega,h<cap?id(A):null],
        ['O'+i,omega,id(A)]
      ]) {
        assert.deepEqual(rule(w,t,5,cap),expect)
        for(const good of [false,true]) {
          assert.deepEqual(execute(w,t,good,5,cap),expect)
          stats.caps++
        }
      }
    }
  }
  if(process.argv.includes('--check')) assert.deepEqual(stats,{
    scoped:482,words:40,rows:309632,accepted:220862,examples:144,emittedRows:1152,caps:36
  })
  console.log(stats)
}
