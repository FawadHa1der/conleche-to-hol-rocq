// Small interleaved histories. The arrays are in public check_declarations
// order, the reverse of BottomRun's stored lists. Only the names used here
// are modelled. No BottomRun or transport proof is imported by --emit.
import assert from 'node:assert/strict'
const timeout=0,ok=1,duplicate=2,malformed=3,mismatch=4,unknown=5
const source=`From Stdlib Require Import List String NArith.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import BodyChecks SwitchKey.
Import ListNotations.
Open Scope string_scope.
Definition pi := EPi NameAnon BDefault.
Definition fn := ELam NameAnon BDefault.
Definition P := pi (ESort LZero) (EBVar 0).
Definition I0 := tag_type false.
Definition ident a := fn a (EBVar 0).
Definition nm (n:N) := NameNum NameAnon n.
Definition plus := NameStr nat_name "add".
Definition dot := NameStr NameAnon "Nat.add".
Definition other := NameStr (NameStr NameAnon "Other") "add".
Fixpoint tower a k := match k with 0 => a | S n => pi a (tower a n) end.
Fixpoint last a k := match k with 0 => EBVar 0 | S n => fn a (last a n) end.
Definition opaqueId n a := InputOpaque n [] (pi a a) (ident a) false.
Definition defId n a := InputDefinition HintAbbrev n [] (pi a a) (ident a) InputSafe.
Definition prove n a k := InputTheorem n [] (tower a k) (last a k).
Definition bad n a := InputOpaque n [] (pi a a) (EApp (ident a) (ident a)) false.
Definition answer (r:result environment) :=
  match r with
  | Decline OutOfFuel => 0 | Accept _ => 1 | Reject DuplicateDeclaration => 2
  | Reject MalformedDeclaration => 3 | Reject TypeMismatch => 4
  | Reject UnknownConstant => 5 | _ => 9 end.
Definition run env xs := map (fun f => answer (check_declarations f env xs)) (seq 0 9).
Example fresh_primitive : find_decl plus ds = None /\\ find_decl plus [] = None.
Proof. split; reflexivity. Qed.
Definition expected i :=
  match i with
  | InputAxiom n ps a _ => Build_declaration n ps a None DAssumption HintOpaque
  | InputDefinition h n ps a t _ => Build_declaration n ps a (Some t) DDefinition h
  | InputTheorem n ps a t => Build_declaration n ps a (Some t) DTheorem HintOpaque
  | InputOpaque n ps a t _ => Build_declaration n ps a (Some t) DOpaque HintOpaque
  | InputUnsupported => Build_declaration NameAnon [] P None DUnsupported HintOpaque
  end.
Definition installed env xs := check_declarations 7 env xs =
  Accept (List.app (rev (map expected xs)) env).`

// Record the local threshold and first outcome in a fresh environment.
// A reserved opaque is rejected before checking its header. A definition
// at Nat.add first checks its body and then fails primitive classification.
const entry=(name,call,cost=2,result=ok)=>({name,call,cost,result,indexed:call.includes('I0')})
const a=entry(101,'opaqueId (nm 101) P'), b=entry(102,'prove (nm 102) P 6',7)
const c=entry(103,'prove (nm 103) I0 6',6), d=entry(104,'defId (nm 104) I0')
const clash=entry(101,'opaqueId (nm 101) I0'), old=entry(91,'opaqueId (nm 91) P')
const dot=entry('dot','defId dot P'), other=entry('other','defId other I0')
const prim=entry('add','defId plus P',2,mismatch), blocked=entry('add','opaqueId plus I0',0,malformed)
const loop=entry(105,'bad (nm 105) P',6,mismatch), split=entry(106,'bad (nm 106) I0',4,mismatch)
const loose=entry(107,'InputOpaque (nm 107) [] (pi P P) (EBVar 0) false',2,malformed)
const ax=entry(108,'InputAxiom (nm 108) [] P false')
const fresh=(env,n)=>env==='[]'||n!==91
function run(env,items,f) {
  const seen=new Set()
  for (const i of items) {
    if (!i.cost) return i.result
    if (seen.has(i.name)||!fresh(env,i.name)) return duplicate
    if (env==='[]' && i.indexed) return f?unknown:timeout
    if (f<i.cost) return timeout
    if (i.result!==ok) return i.result
    seen.add(i.name)
  }
  return ok
}
const fuels=Array.from({length:9},(_,i)=>i)
function census() {
  const s={batches:0,accepted:0,readings:0,reversed:0}
  for (const env of ['[]','ds']) {
    const pool=[a,b,c,d,clash,old,dot,other,prim,blocked,loop,split,loose,ax]
      .filter(i=>env==='ds'||!i.indexed)
    function visit(xs) {
      ++s.batches
      const good=i=>i!==loose&&i!==loop&&i!==split
      const valid=xs.every(i=>good(i) && i.name!=='add' && fresh(env,i.name)) &&
        new Set(xs.map(i=>i.name)).size===xs.length
      const limit=Math.max(0,...xs.map(i=>i.cost))
      const ys=xs.slice().reverse()
      for (const f of fuels) {
        const x=run(env,xs,f), y=run(env,ys,f)
        ++s.readings
        assert.equal(x===ok,valid&&limit<=f)
        assert.equal(x===ok,y===ok)
        if (x===ok) ++s.accepted
        if (x!==y) ++s.reversed
      }
      if (xs.length<3) for (const i of pool) visit([...xs,i])
    }
    visit([])
  }
  return s
}
const plain=[[a,b,ax],[dot,old,a],[a,a],[prim,b],[loose,loop],[a,loose],[prim,dot],[loop,prim]]
const mixed=[[a,c,b,d],[b,c],[dot,other],[ax,d],[a,clash],[prim,blocked],[prim,other],
  [old,loop],[split,loose],[blocked,c],[loop,c],[b,split],[old,blocked],[clash,a,loose]]
// Indexed annotations in [] violate the readiness premise.
const absent=[[a,c],[prim,clash],[blocked,b]]
function emit() {
  console.log(source)
  let count=0
  for (const [env,groups] of [['[]',plain],['ds',mixed],['[]',absent]])
    for (const entries of groups) for (const xs of [entries,entries.slice().reverse()]) {
      const results=fuels.map(f=>run(env,xs,f))
      const inputs='['+xs.map(i=>i.call).join(';')+']'
      console.log('Example sample'+(++count)+' : run '+env+' '+inputs+
        ' = ['+results.join(';')+']. Proof. vm_compute. reflexivity. Qed.')
      if (results[7]===ok)
        console.log('Example output'+count+' : installed '+env+' '+inputs+
          '. Proof. vm_compute. reflexivity. Qed.')
    }
}
if (process.argv.includes('--emit')) emit()
else {
  const stats=census()
  if (process.argv.includes('--check')) {
    assert.deepEqual(stats,{batches:3540,accepted:1859,readings:31860,reversed:10580})
    assert.equal(run('ds',[c],6),ok)
    assert.equal(run('ds',[b],6),timeout)
    assert.equal(run('ds',[old,blocked],7),duplicate)
    assert.equal(run('ds',[blocked,old],7),malformed)
    assert.equal(run('ds',[prim],7),mismatch)
    assert.equal(run('ds',[dot,other],7),ok)
  }
  console.log(stats)
}
