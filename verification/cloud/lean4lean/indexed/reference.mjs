// One global identity, followed by a declaration that actually calls it.
// --emit checks the public LeanPort functions directly. No Joint imports.
// A leaf is the article's forall P : Prop, P. Arrow types use pairs.
import assert from 'node:assert/strict'
const ok=1, mismatch=2, duplicate=3, reserved=4, missing=5, arity=6
const range=n=>Array.from({length:n},(_,i)=>i)
const pi=a=>[a,a]
const spine=(n,r=false)=>!n?0:r?[0,spine(n-1,r)]:[spine(n-1),0]
const size=a=>a?1+size(a[0])+size(a[1]):3
const depth=(a,i)=>a?1+depth(a[i],i):0
const equal=(a,b)=>a===b||!!a&&!!b&&equal(a[0],b[0])&&equal(a[1],b[1])
function price(a,b) {
  if (size(a)<=256 && equal(a,b)) return 1
  if (!a) return 5
  if (!b) return 4+depth(a[0],1)
  return 1+Math.max(price(a[0],b[0]),equal(a[0],b[0])?price(a[1],b[1]):0)
}
// Modes 0..4 are assumption, abbreviation, theorem, opaque, and
// definition with HintOpaque. Delta eligibility depends on the kind.
const expands=s=>s===1||s===2||s===4
const expect=(f,c,code=ok)=>f<c?0:code
function run(s,a,repair,f) {
  const header=pi(a), domain=repair?header:a, global=pi(domain)
  const enter=s===0 ? 2 : Math.max(2,price(global,global),s===2?1+depth(global,1):0)
  const install=expect(f,enter)
  const type=expect(f,1+price(domain,header),equal(domain,header)?ok:mismatch)
  const check=type===ok ? expect(f,price(domain,header)) : type
  const batch=install===ok?check:install
  const whnf=expect(f,2)
  const lookup=expect(f,1)
  return [install,lookup,lookup,whnf,type,check,
    type===ok ? expect(f,price(domain,a),mismatch) : type,
    expect(f,1+price(domain,domain)),batch,
    install===ok ? expect(f,2,duplicate) : install,expect(f,2,missing),
    batch===ok?whnf:batch,
    type===ok?expect(f,3+depth(a,1)):type]
}
// A second traversal charges conversion by actually entering products,
// including the bottom leaf's own product. A header's right spine
// ends in Prop. An alpha comparison restarts with a 256-node budget.
const P=Symbol('Prop')
function convert(a,b,f) {
  if (!f) return 0
  if (a===P) return expect(f,4,mismatch)
  if (b===P) return expect(f,3+depth(a,1),mismatch)
  if (size(a)<=256 && equal(a,b)) return ok
  const dom=convert(a?a[0]:P,b?b[0]:P,f-1)
  return dom===ok?convert(a[1],b[1],f-1):dom
}
const id=a=>({id:a}), ref=(key,levels=0)=>({key,levels})
const first=ref(97), second=ref(98), plus='Nat/add'
const find=(env,x)=>env.find(e=>e.key===x.key)
const error=(env,x)=>!find(env,x)?missing:x.levels?arity:ok
function infer(env,x,f) {
  if (!f) return [0]
  if ('key' in x) return [error(env,x),find(env,x)?.type]
  if ('id' in x) return [expect(f,2),pi(x.id)]
  if ('slot' in x) return [ok,x.slot]
  const [c,ty]=infer(env,x[0],f)
  if (c!==ok || f<2) return [c===ok?0:c]
  const [d,arg]=infer(env,x[1],f)
  return [d===ok?convert(ty[0],arg,f-1):d,ty[1]]
}
function check(env,x,expected,f) {
  if (f<2) return 0
  const [c,ty]=infer(env,x,f)
  return c===ok?convert(ty,expected,f):c
}
function reduce(env,x,f) {
  if (!f) return [0]
  if ('id' in x) return [ok,x]
  if ('key' in x) {
    const c=error(env,x), entry=find(env,x)
    if (c!==ok) return [c]
    return expands(entry.s)?reduce(env,entry.body,f):[ok,x]
  }
  if (f<2) return [0]
  const [c,y]=reduce(env,x[0],f-1)
  if (c!==ok) return [c]
  return 'id' in y?reduce(env,x[1],f-1):[ok,x]
}
function admit(env,r,f) {
  if (r.key===plus && ![1,4].includes(r.s)) return reserved
  if (find(env,r)) return duplicate
  if (f<2 || (r.s===2 && depth(r.type,1)>=f)) return 0
  const c=r.s===0 ? ok : check(env,r.body,r.type,f)
  if (c!==ok) return c
  if (r.key===plus) return mismatch
  env.unshift(r)
  return ok
}
function meter(s,a,repair,f) {
  const d=repair?pi(a):a, x=[first,id(a)]
  const r={key:97,s,body:s===0?null:id(d),type:pi(d)}
  const y={key:98,s:1,body:x,type:pi(a)}
  // Isolated calls use the installed table even below admission fuel.
  // The history calls start empty and stop at the first failure.
  const env=[r], history=[], install=admit(history,r,f)
  const batch=install===ok?admit(history,y,f):install
  const again=install===ok?admit(history,{...y,key:97},f):install
  const [code,normal]=reduce(env,x,f)
  if (code===ok) assert.deepEqual(normal,expands(s)?id(a):x)
  if (batch===ok) assert.deepEqual(reduce(history,second,f),[ok,normal])
  if (repair) {
    assert.deepEqual(reduce([y,r],second,f),f<2?[0]:[ok,normal])
    assert.equal(infer([y,r],second,f)[0],expect(f,1))
  }
  return [install,infer(env,first,f)[0],reduce(env,first,f)[0],code,infer(env,x,f)[0],
    check(env,x,pi(a),f),check(env,x,a,f),infer(env,[first,{slot:d}],f)[0],
    batch,again,admit([],y,f),batch===ok?ok:batch]
}
const names=['assume','abbrev','theorem','opaque','hint']
const prelude=`From Stdlib Require Import List String NArith.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.
Open Scope string_scope.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition arrow := EPi NameAnon BDefault.
Definition dbl a := arrow a a.
Definition ident a := ELam NameAnon BDefault a (EBVar 0).
Definition first := NameNum NameAnon 97%N.
Definition second := NameNum NameAnon 98%N.
Definition ref n := EConst n [].
Definition call a := EApp (ref first) (ident a).
Definition request s n d :=
  match s with
  | 0 => InputAxiom n [] (dbl d) false
  | 1 => InputDefinition HintAbbrev n [] (dbl d) (ident d) InputSafe
  | 2 => InputTheorem n [] (dbl d) (ident d)
  | 3 => InputOpaque n [] (dbl d) (ident d) false
  | _ => InputDefinition HintOpaque n [] (dbl d) (ident d) InputSafe
  end.
Definition entry s d :=
  Build_declaration first [] (dbl d)
    (match s with 0 => None | _ => Some (ident d) end)
    (match s with 0=>DAssumption | 2=>DTheorem | 3=>DOpaque | _=>DDefinition end)
    (match s with 1=>HintAbbrev | _=>HintOpaque end).
Definition next n a := InputDefinition HintAbbrev n [] (dbl a) (call a) InputSafe.
Definition added a := Build_declaration second [] (dbl a) (Some (call a)) DDefinition HintAbbrev.
Definition status {X} (r:result X) :=
  match r with
  | Decline OutOfFuel => 0 | Accept _ => 1 | Reject TypeMismatch => 2
  | Reject DuplicateDeclaration => 3 | Reject MalformedDeclaration => 4
  | Reject UnknownConstant => 5 | Reject UniverseArity => 6 | _ => 9 end.
Definition reads e (r:result expr) :=
  match r with Accept y => if expr_eqb e y then 1 else 8 | _ => status r end.
Definition row s (a:expr) (repair unfoldable:bool) f :=
  let d := if repair then dbl a else a in
  let env := [entry s d] in
  let q := request s first d in
  let head := if unfoldable then ident d else ref first in
  let value := if unfoldable then ident a else call a in
  let g := empty_context in
  let slots := push_binding g d None in
  let batch := check_declarations f [] [q;next second a] in
  [status (admit f [] q);
   reads (dbl d) (infer f env [] g (ref first));
   reads head (whnf f env [] g (ref first));
   reads value (whnf f env [] g (call a));
   reads d (infer f env [] g (call a));
   status (check f env [] g (call a) (dbl a));
   status (check f env [] g (call a) a);
   reads d (infer f env [] slots (EApp (ref first) (EBVar 0)));
   status batch;
   status (check_declarations f [] [q;next first a]);
   status (check_declarations f [] [next second a;q]);
   match batch with
   | Accept e => reads value (whnf f e [] g (ref second))
   | _ => status batch end;
   status (check_defeq f env [] g (call a) (ident a))].
(* Install before measuring, so the new reference is visible even
   when the measurement fuel is too low to repeat the admission. *)
Definition follow s a (unfoldable:bool) budget f :=
  let q := request s first (dbl a) in
  match check_declarations budget [] [q;next second a] with
  | Accept e =>
    let value := if unfoldable then ident a else call a in
    [reads (dbl a) (infer f e [] empty_context (ref second));
     reads value (whnf f e [] empty_context (ref second))]
  | _ => [9] end.
Definition plus := NameStr nat_name "add".
Definition dot := NameStr NameAnon "Nat.add".
Definition controls f :=
  let env := [entry 1 (dbl B)] in
  let wrong := EConst first [LZero] in
  [status (admit f env (request 3 first B));
   status (admit f [] (request 3 plus B));
   status (admit f [] (request 1 plus B));
   status (admit f [] (request 1 dot B));
   status (admit f env (next plus B));
   status (admit f env (next first B));
   status (infer f env [] empty_context wrong);
   status (whnf f env [] empty_context wrong);
   status (infer f [] [] empty_context (call B));
   status (whnf f [] [] empty_context (call B))].
`
function guards(f) {
  const env=[{key:97,s:1,body:id(pi(0)),type:pi(pi(0))}]
  const req=(key,s)=>({key,s,type:pi(0),body:id(0)})
  const x=[first,id(0)], wrong=ref(97,1)
  const next=key=>({...req(key,1),body:x})
  const result=[admit(env,req(97,3),f),admit([],req(plus,3),f),
    admit([],req(plus,1),f),admit([],req('Nat.add',1),f),
    admit(env,next(plus),f),admit(env,next(97),f),
    infer(env,wrong,f)[0],reduce(env,wrong,f)[0],infer([],x,f)[0],reduce([],x,f)[0]]
  assert.deepEqual(result,[duplicate,reserved,expect(f,2,mismatch),expect(f,2),
    expect(f,2,mismatch),duplicate,expect(f,1,arity),expect(f,1,arity),
    expect(f,1,missing),expect(f,2,missing)])
  return result
}
const emit=process.argv.includes('--emit')
const print=s=>{if(emit) console.log(s)}
const fmt=rows=>JSON.stringify(rows).replaceAll(',',';')
const type=a=>!a?'B':equal(a[0],a[1])?'(dbl '+type(a[0])+')':
  '(arrow '+type(a[0])+' '+type(a[1])+')'
const stats={cases:0,readings:0,controls:0,installs:0,rows:0}
print(prelude)
function trace(label,call,rows) {
  ++stats.controls
  stats.rows+=rows.length
  print('Example '+label+' : map ('+call+') (seq 0 '+rows.length+') = '+fmt(rows)+
    '. Proof. vm_compute. reflexivity. Qed.')
}
trace('negative','controls',range(6).map(guards))
// Every ordered tree through six arrows and larger cases on both
// sides of the alpha budget. Emit a smaller set of direct controls.
const trees=[[0]]
for (let n=1;n<=6;n++) trees.push(range(n).flatMap(i=>trees[i].flatMap(a=>
  trees[n-1-i].map(b=>[a,b]))))
const direct=[0,spine(4),spine(4,true),[spine(2,true),spine(3)],spine(31),spine(32)]
const cases=[...direct,spine(63),spine(64),...trees.flat().filter(a=>!direct.some(b=>equal(a,b)))]
for (const s of range(5)) for (const repair of [false,true]) {
  for (const [i,a] of cases.entries()) {
    const label=names[s]+'_'+(repair?'fixed_':'self_')+i
    const d=repair?pi(a):a
    const n=repair ? 1+price(d,d) : 6+depth(a,0)
    const rows=range(Math.max(n,price(pi(d),pi(d)),2+depth(d,1),price(d,a),3+depth(a,1))+2).map(f=>run(s,a,repair,f))
    for (const [f,row] of rows.entries()) {
      assert.deepEqual(meter(s,a,repair,f),row.slice(0,12))
      assert.equal(row[4],expect(f,n,repair?ok:mismatch))
      assert.equal(row[3],expect(f,2))
      assert.equal(row[5],row[4])
      assert.equal(row[8]===ok,row[0]===ok && row[4]===ok)
      stats.readings+=row.length
    }
    ++stats.cases
    if (i>=direct.length || (i>2 && s!==1) || (i>=4 && !repair)) continue
    trace(label,'row '+s+' '+type(a)+' '+repair+' '+expands(s),rows)
    if (repair) {
      const t=type(a), head='(dbl '+t+')'
      trace('follow_'+label,'follow '+s+' '+t+' '+expands(s)+' '+(rows.length-1),
        range(4).map(f=>[expect(f,1),expect(f,2)]))
      ++stats.installs
      print('Example installed_'+label+' : check_declarations '+(rows.length-1)+
        ' [] [request '+s+' first '+head+';next second '+t+'] = Accept [added '+t+
        ';entry '+s+' '+head+']. Proof. vm_compute. reflexivity. Qed.')
    }
  }
}
if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{cases:2010,readings:268515,controls:53,installs:18,rows:441})
  assert.deepEqual([31,32,63,64].map(n=>1+price(pi(spine(n)),pi(spine(n)))),[2,3,3,4])
}
if (!emit) console.log(stats)
