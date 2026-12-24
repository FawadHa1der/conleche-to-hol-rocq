// Extension experiments on the ordinary arrow image. The source model
// tracks only the names these small histories can read, never runtime
// values of declarations. --emit imports no theorem predicting an answer.
import assert from 'node:assert/strict'

const ok=1, loose=2, expectedPi=3, mismatch=4, duplicate=5, malformed=6, arity=7, unknown=8
const leaf=0, arrow=[leaf,leaf], right=n=>n ? [leaf,right(n-1)] : leaf
const lam=(a,b)=>({a,b}), id=a=>lam(a,0)
const identity=id(leaf), step=id(arrow), nested=[step,[step,identity]]
const pair=Array.isArray
const depth=a=>pair(a) ? 1+depth(a[1]) : 0
const size=a=>pair(a) ? 1+size(a[0])+size(a[1]) : 9
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b)
const read=(env,n)=>env.find(x=>x.name===n)
const base=[70,91].map(name=>({name,params:1}))
const fresh=96

// At fuel two each candidate requests the type A -> A. It either
// supplies the identity at A, cites name 97, or applies the identity
// at A -> A to name 98. Only A = B(false) occurs in these histories.
const refs=[null,97,98]
function push(env,style,name) {
  if (read(env,name)) return duplicate
  const ref=refs[style]
  if (ref!==null && !read(env,ref)) return unknown
  return [{name,params:0,style},...env]
}
const trace=[]
function histories() {
  const stats={visits:0,accepted:0,duplicate:0,missing:0,occupied:0}
  const alphabet=[70,91,96,97,98,99,100]
  function visit(env,used,k) {
    // Every successful extension preserves the type constructor's arity.
    assert.equal(read(env,70).params,1)
    if (read(env,fresh)) ++stats.occupied
    if (!k) return
    for (const name of alphabet) for (const [style,ref] of refs.entries()) {
      ++stats.visits
      const next=push(env,style,name)
      if (name===70 || name===91 || used.includes(name)) {
        assert.equal(next,duplicate)
        trace.push(duplicate)
        ++stats.duplicate
      } else if (ref!==null && !used.includes(ref)) {
        assert.equal(next,unknown)
        trace.push(unknown)
        ++stats.missing
      } else {
        assert.ok(pair(next))
        trace.push(read(next,fresh) ? 11 : ok)
        ++stats.accepted
        visit(next,[...used,name],k-1)
      }
    }
  }
  visit(base,[],4)
  // A manually shadowed constructor loses that arity.
  assert.equal(read([{name:70,params:0},...base],70).params,0)
  return stats
}

// Predict the first conclusive fuel for the bounded examples below.
// All annotations and terms here fit a single alpha comparison.
function compare(a,b) {
  assert.ok(size(a)<=256 && size(b)<=256)
  if (same(a,b)) return 1
  if (!pair(a)) return pair(b) ? 3 : 7
  if (!pair(b)) return 2+depth(a)
  const d=compare(a[0],b[0])
  return 1+(same(a[0],b[0]) ? Math.max(d,compare(a[1],b[1])) : d)
}
function infer(g,t) {
  if (typeof t==='number') return t<g.length ? [1,ok,g[t]] : [1,loose]
  if (!pair(t)) {
    const [fuel,code,b]=infer([t.a,...g],t.b)
    return [Math.max(2,fuel),code,[t.a,b]]
  }
  const [f,c,a]=infer(g,t[0])
  if (c!==ok) return [f,c]
  if (!pair(a)) return [Math.max(f,3),expectedPi]
  const [h,e,b]=infer(g,t[1]), n=Math.max(2,f,h)
  if (e!==ok) return [n,e]
  return [Math.max(n,1+compare(a[0],b)),same(a[0],b)?ok:mismatch,a[1]]
}
function check(g,t,b) {
  const [f,c,a]=infer(g,t)
  return c===ok ? [Math.max(f,2,compare(a,b)),same(a,b)?ok:mismatch] : [Math.max(f,2),c]
}
function nodes(t) {
  if (typeof t==='number') return 1
  return pair(t) ? 1+nodes(t[0])+nodes(t[1]) : 1+size(t.a)+nodes(t.b)
}
function raw(t,u,a) {
  assert.ok(nodes(t)<=256 && nodes(u)<=256 && size(a)<=256)
  if (same(t,u)) return 1
  if (t.a!==undefined && u.a!==undefined) return 1+raw(t.b,u.b,a[1])
  return 1+Math.max(2,depth(a))
}
function equality(g,t,u) {
  const [f,c,a]=infer(g,t)
  if (c!==ok) return [f,c]
  const [h,e,b]=infer(g,u)
  if (e!==ok) return [Math.max(f,h),e]
  const n=Math.max(f,h,compare(a,b))
  return same(a,b) ? [Math.max(n,raw(t,u,a)),ok] : [n,mismatch]
}

const ty=a=>pair(a)? '(pi '+ty(a[0])+' '+ty(a[1])+')' : a?'pos':'neg'
const term=t=>typeof t==='number' ? '(EBVar '+t+')' : pair(t) ?
  '(EApp '+term(t[0])+' '+term(t[1])+')' : '(fn '+ty(t.a)+' '+term(t.b)+')'
const context=g=>'(ctx ['+g.map(ty).join(';')+'])'
const prelude=`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import LimitDecl SwitchKey BodyChecks.
Import ListNotations.
Definition neg := tag_type false.
Definition pos := tag_type true.
Definition pi := EPi NameAnon BDefault.
Definition fn := ELam NameAnon BDefault.
Definition ident0 := fn neg (EBVar 0).
Definition head0 := pi neg neg.
Definition ctx (tys:list expr) := fold_right (fun a g => push_binding g a None) empty_context tys.
Definition status {A} (x:result A) :=
  match x with
  | Decline OutOfFuel => 0 | Accept _ => 1 | Reject LooseBoundVariable => 2
  | Reject ExpectedPi => 3 | Reject TypeMismatch => 4
  | Reject DuplicateDeclaration => 5 | Reject MalformedDeclaration => 6
  | Reject UniverseArity => 7 | Reject UnknownConstant => 8 | _ => 9 end.
Definition typed_as a (r:result expr) :=
  match r with Accept e => if expr_eqb e a then 1 else 10 | _ => status r end.
Definition readings f (p:nat -> nat) := [p (f-1); p f; p (f+1)].
Definition a := NameNum NameAnon 97%N.
Definition b := NameNum NameAnon 98%N.
Definition c := NameNum NameAnon 99%N.
Definition alias := EConst a [].
Definition nested := EApp (fn head0 (EBVar 0)) (EConst b []).
Definition q1 := InputOpaque a [] head0 ident0 false.
Definition q2 := InputDefinition (HintRegular 6%N) b [] head0 alias InputSafe.
Definition q3 := InputTheorem c [] head0 nested.
Definition ds1 := Build_declaration a [] head0 (Some ident0) DOpaque HintOpaque :: ds.
Definition ds2 := Build_declaration b [] head0 (Some alias) DDefinition (HintRegular 6%N) :: ds1.
Definition ds3 := Build_declaration c [] head0 (Some nested) DTheorem HintOpaque :: ds2.
Example install1 : admit 2 ds q1 = Accept ds1. Proof. vm_compute. reflexivity. Qed.
Example install2 : admit 2 ds1 q2 = Accept ds2. Proof. vm_compute. reflexivity. Qed.
Example install3 : admit 2 ds2 q3 = Accept ds3. Proof. vm_compute. reflexivity. Qed.
Example chain : check_declarations 2 ds [q1;q2;q3] = Accept ds3.
Proof. vm_compute. reflexivity. Qed.
Definition probe := InputOpaque fresh [] head0 ident0 false.
Definition ds4 := Build_declaration fresh [] head0 (Some ident0) DOpaque HintOpaque :: ds3.
Example occupy : admit 2 ds3 probe = Accept ds4. Proof. vm_compute. reflexivity. Qed.
(* Only the following environment bypasses public admission. *)
Definition masked := Build_declaration nameB [] head0 (Some ident0) DOpaque HintOpaque :: ds3.
`
const traceCode=`(* Finite cross-check of every attempted extension in the JS traversal.
   The reference to a or b may be missing. A duplicate wins even then. *)
Definition choices (i:N) :=
  let n := NameNum NameAnon i in
  [InputOpaque n [] head0 ident0 false;
   InputDefinition (HintRegular 6%N) n [] head0 alias InputSafe;
   InputTheorem n [] head0 nested].
Definition requests := flat_map choices [70;91;96;97;98;99;100]%N.
Definition observations env :=
  let t := EApp (fn head0 (EBVar 0)) (EApp (fn head0 (EBVar 0)) ident0) in
  let self := EApp ident0 ident0 in
  let slots := ctx [neg;neg] in
  let eq f := status (check_defeq f env [] slots (EBVar 0) (EBVar 1)) in
  [typed_as head0 (infer 2 env [] empty_context t);
   status (check 2 env [] empty_context t head0);
   eq 2; eq 3; status (infer 4 env [] empty_context self);
   status (admit 2 env probe)].
(* Codes 1 and 11 both mean success. In the latter case the trial
   name has become occupied. A 9 would signal any unexpected result. *)
Definition classify env :=
  match observations env with
  | [1;1;0;1;4;1] => 1
  | [1;1;0;1;4;5] => 11
  | _ => 9
  end.
Fixpoint trace depth env : list nat :=
  match depth with
  | 0 => []
  | S k => flat_map (fun q =>
      match admit 2 env q with
      | Accept next => classify next :: trace k next
      | Reject DuplicateDeclaration => [5]
      | Reject UnknownConstant => [8]
      | _ => [9]
      end) requests
  end.`
const emit=process.argv.includes('--emit')
const controls={installs:5,infer:0,check:0,equality:0,admit:0,guards:0}
const example=(kind,call,[f,code])=>{
  const i=++controls[kind]
  if (emit) console.log('Example '+kind+'_'+i+' : readings '+(f||1)+' (fun n => '+call+
    ') = ['+(f ? 0 : code)+';'+code+';'+code+']. Proof. vm_compute. reflexivity. Qed.')
}
if (emit) console.log(prelude)
const self=[identity,identity]
const malformedTerm=lam(leaf,[0,0])
const slots=[leaf,leaf]
const envs=['ds','ds1','ds2','ds3','ds4']
const arrowCases=[
  [[],nested,arrow], [[],nested,[leaf,1]], [[],self,arrow], [[],malformedTerm,arrow],
  [slots,[identity,1],leaf], [[[leaf,1],leaf],[0,1],1], [[[leaf,1],1],[0,1],1],
  [[leaf],0,right(6)], [[right(6)],0,leaf], [[],lam(leaf,2),leaf]
]
const equalityCases=[
  [[],nested,identity], [[],identity,nested], [[],self,self], [slots,0,1],
  [slots,lam(leaf,1),lam(leaf,2)], [[right(6),right(6)],0,1],
  [[leaf,right(6)],0,1], [[leaf,right(6)],1,0], [[],self,0], [[],0,self]
]
for (const e of envs) {
  for (const [g,t,b] of arrowCases) {
    const args=' n '+e+' [] '+context(g)+' '+term(t)
    const s=infer(g,t)
    example('infer','typed_as '+ty(s[1]===ok?s[2]:leaf)+' (infer'+args+')',s)
    example('check','status (check'+args+' '+ty(b)+')',check(g,t,b))
  }
  for (const [g,t,u] of equalityCases)
    example('equality','status (check_defeq n '+e+' [] '+context(g)+' '+term(t)+' '+term(u)+')',
      equality(g,t,u))
  for (const [t,b] of [[nested,arrow],[self,arrow],[nested,right(6)]]) {
    for (const [start,end] of [['InputOpaque',' false'],['InputTheorem',''],['InputDefinition HintAbbrev',' InputSafe']]) {
      const [f,c]=check([],t,b)
      const threshold=start==='InputTheorem' ? Math.max(depth(b),f) : f
      const decl=start+' fresh [] '+ty(b)+' '+term(t)+end
      example('admit','status (admit n '+e+' ('+decl+'))',e==='ds4' ? [0,duplicate] : [threshold,c])
    }
  }
}
// Checks decided at zero use [0,1,2].
for (const [call,answer] of [
  ['admit n ds q1',[2,ok]], ['admit n ds q2',[2,unknown]], ['admit n ds q3',[2,unknown]],
  ['admit n ds1 q1',[0,duplicate]], ['admit n ds3 (InputOpaque nameB [] head0 ident0 false)',[0,duplicate]],
  ['admit n ds3 (InputOpaque nat_name [] head0 ident0 false)',[0,malformed]],
  ['infer n masked [] empty_context ident0',[1,arity]],
  ['check n masked [] empty_context ident0 head0',[1,arity]],
  ['admit n masked probe',[1,arity]],
  ['check_defeq n masked [] (ctx [neg;neg]) (EBVar 0) (EBVar 1)',[2,arity]]
]) example('guards','status ('+call+')',answer)
// These readings are the fixed part of classify in the emitted traversal.
assert.deepEqual(infer([],nested),[2,ok,arrow])
assert.deepEqual(check([],nested,arrow),[2,ok])
assert.deepEqual(equality(slots,0,1),[3,ok])
assert.deepEqual(infer([],self).slice(0,2),[4,mismatch])
assert.deepEqual(equality([leaf,right(6)],0,1),[3,mismatch])
assert.deepEqual(equality([leaf,right(6)],1,0),[8,mismatch])
const totals=histories()
assert.equal(trace.length,totals.visits)
if (emit) {
  console.log(traceCode)
  const chunks=[]
  for (let i=0;i<trace.length;i+=42) chunks.push('['+trace.slice(i,i+42).join(';')+']')
  console.log('Example all_transitions : trace 4 ds = concat [\n '+chunks.join(';\n ')+'].')
  console.log('Proof. vm_compute. reflexivity. Qed.')
} else {
  const stats={histories:totals,controls,triples:Object.values(controls).reduce((x,y)=>x+y)-controls.installs}
  if (process.argv.includes('--check')) assert.deepEqual(stats,{
    histories:{visits:4116,accepted:975,duplicate:2817,missing:324,occupied:677},
    controls:{installs:5,infer:50,check:50,equality:50,admit:45,guards:10},
    triples:205
  })
  console.log(stats)
}
