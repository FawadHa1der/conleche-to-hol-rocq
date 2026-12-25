// Independent controls. Compute expected residuals by expanding one
// raw head at a time, without any cost table or Joint imports.
import assert from 'node:assert/strict'

console.log(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations.
Import ListNotations.
Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition ar := EPi NameAnon BDefault.
Definition x := EBVar 0.
Definition key n := NameNum NameAnon (N.of_nat n).
Fixpoint word (w:list nat) :=
  match w with []=>x | i::xs=>EApp (EConst (key i) []) (word xs) end.
Definition fn a w := ELam NameAnon BDefault a (word w).
Definition req a j w := InputDefinition HintOpaque (key j) [] (ar a a) (fn a w) InputSafe.
Definition node a j w := Build_declaration (key j) [] (ar a a) (Some (fn a w)) DDefinition HintOpaque.
Definition assume a j := InputAxiom (key j) [] (ar a a) false.
Definition bare a j := Build_declaration (key j) [] (ar a a) None DAssumption HintOpaque.
Definition g a := push_binding empty_context a None.
Definition prior a := [node a 3 [];bare a 41].
Definition more a := [req a 19 [3;41;3];assume a 71;req a 7 [19;71;3];req a 31 [3;71;7]].
Definition out a := [node a 31 [3;71;7];node a 7 [19;71;3];bare a 71;node a 19 [3;41;3];node a 3 [];bare a 41].
Definition see a n w := whnf n (out a) [] (g a) (word w).
Definition typed a w := check 32 (out a) [] (g a) (word w) a.
Definition equal a w v := check_defeq 32 (out a) [] (g a) (word w) (word v).`)
const shapes = [[], ['B']]
for (let size=2; size<=5; size++) {
  const xs=[]
  for (let i=1;i<size;i++)
    for (const l of shapes[i]) for (const r of shapes[size-i])
      xs.push('(ar '+l+' '+r+')')
  shapes.push(xs)
}
const trees=shapes.flat()
assert.equal(trees.length,23)
const bodies = new Map([[3,[]],[19,[3,41,3]],[7,[19,71,3]],[31,[3,71,7]]])
const fmt = w => '['+w.join(';')+']'
for (const [i,tree] of trees.entries()) {
  const a='domain'+i
  console.log('Definition '+a+' := '+tree+'.')
  const test=(tag,prop)=>console.log('Example '+tag+'_'+i+' : '+prop.replaceAll('@',a)+
    '.\nProof. vm_compute. reflexivity. Qed.')
  test('prefix','check_declarations 32 [] [assume @ 41;req @ 3 []]=Accept (prior @)')
  test('admission','check_declarations 32 (prior @) (more @)=Accept (out @)')
  test('forward','check_declarations 32 (prior @) (rev (more @))=Reject UnknownConstant')
  test('duplicate','check_declarations 32 (out @) [assume @ 41]=Reject DuplicateDeclaration')
  for (const input of [[7,19],[31,41],[71,7,19]]) {
    const residual=input.slice()
    let d=0
    while (bodies.has(residual[0])) {
      residual.unshift(...bodies.get(residual.shift()))
      ++d
    }
    assert([41,71].includes(residual[0]))
    const cost=d ? 3 : 2
    const tag='call'+input[0]
    const w=fmt(input), r=fmt(residual)
    test(tag+'_typed','typed @ '+w+'=Accept tt')
    test(tag+'_starved','see @ '+(cost-1)+' '+w+'=Decline OutOfFuel')
    test(tag+'_result','see @ '+cost+' '+w+'=Accept (word '+r+')')
    test(tag+'_recheck','typed @ '+r+'=Accept tt')
    test(tag+'_conversion','equal @ '+w+' '+r+'=Accept tt')
  }
}
