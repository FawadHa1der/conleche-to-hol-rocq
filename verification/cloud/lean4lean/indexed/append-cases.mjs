// Emit closed tests against LeanPort alone. These cases use a monomorphic
// bottom domain. The exact admitted environment must match, including all
// names, bodies and insertion order.
import assert from 'node:assert/strict'

const cases=new Set()
function test(name,expected) {
  assert.ok(!cases.has(name))
  cases.add(name)
  console.log(`Example ${name} : ${expected}.\nProof. vm_compute. reflexivity. Qed.`)
}
console.log(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.

Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition T := EPi NameAnon BDefault B B.
Definition x := EBVar 0.
Definition g := push_binding empty_context B None.
Definition key n := NameNum NameAnon (N.of_nat n).
Fixpoint word (w:list nat) :=
  match w with []=>x | i::xs=>EApp (EConst (key i) []) (word xs) end.
Definition fn w := ELam NameAnon BDefault B (word w).
Definition req j w := InputDefinition HintOpaque (key j) [] T (fn w) InputSafe.
Definition node j w := Build_declaration (key j) [] T (Some (fn w)) DDefinition HintOpaque.
Definition bare j := Build_declaration (key j) [] T None DAssumption HintOpaque.
Definition ax j := InputAxiom (key j) [] T false.
Definition submit := check_declarations.
Definition eval env w := whnf 12 env [] g (word w).
Definition type_ok env w := check 12 env [] g (word w) B.`)

const list=xs=>'['+xs.join(';')+']'
const rows=(xs,request=false)=>list(xs.map(([j,w])=>w===null?
  (request?'ax ':'bare ')+j:(request?'req ':'node ')+j+' '+list(w)))
const table=xs=>rows(xs.toReversed())
const inputs=xs=>rows(xs,true)

// Same selected names and type. The public checker can also use an
// assumption where the selected forwarding grammar requires a definition.
for(const opaque of [false,true]) {
  const id=opaque?'assumption':'definition'
  const old=[[29,[]],[7,opaque?null:[]],[103,[29]]]
  const more=[[41,[7]],[3,[41,41]]]
  const base=table(old),out=table([...old,...more])
  test('prefix_'+id,`submit 8 [] ${inputs(old)}=Accept ${base}`)
  test('append_'+id,`submit 2 ${base} ${inputs(more)}=Accept ${out}`)
  test('typed_'+id,`type_ok ${out} [3]=Accept tt`)
  test('observe_'+id,`eval ${out} [3]=Accept (word ${opaque?'[7;41]':'[]'})`)
  test('duplicate_'+id,`submit 8 ${base} [req 7 []]=Reject DuplicateDeclaration`)
  test('forward_'+id,`submit 8 ${base} [req 3 [41]; req 41 [7]]=Reject UnknownConstant`)
}

// Compare public checking with one-step availability using a prior
// prefix. Try every word of length up to two around the new names.
const old=[[29,[]],[7,[29]],[103,null]]
const words=[[],...[7,29,41,3,99].flatMap(i=>[[i],...[7,29,41,3,99].map(j=>[i,j])])]
for(const [i,w] of words.entries()) {
  for(const after of [false,true]) {
    const fresh=after?[[41,[7]], [3,w]]:[[41,w],[3,[41]]]
    const known=new Set(old.map(([n])=>n))
    let ok=true
    for(const [name,body] of fresh) {
      if(!body.every(n=>known.has(n))) ok=false
      known.add(name)
    }
    const expected=ok?'Accept '+table([...old,...fresh]):'Reject UnknownConstant'
    test('word_'+i+'_'+Number(after),`submit 2 ${table(old)} ${inputs(fresh)}=${expected}`)
  }
}
// Raw environments can have hidden stale bindings. No claim of
// certification or reachability via public declarations in these tests.
test('cycle_header','submit 2 [node 7 [7]] [req 41 [7]]=Accept [node 41 [7];node 7 [7]]')
test('shadow_older','eval [node 41 [7];node 7 [];bare 7] [41]=Accept x')
test('shadow_newer','eval [node 41 [7];bare 7;node 7 []] [41]=Accept (word [7])')
test('timeout','submit 1 [node 7 []] [req 41 [7]]=Decline OutOfFuel')
