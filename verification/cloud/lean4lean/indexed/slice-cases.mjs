// Independent concrete controls. Only LeanPort modules enter the
// generated file. The two old orders realize the same named word.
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
Definition other := InputAxiom (key 103) [] (ar B B) false.
Definition bare := Build_declaration (key 103) [] (ar B B) None DAssumption HintOpaque.
Definition g a := push_binding empty_context a None.
Definition observe a f env w := whnf f env [] (g a) (word w).
Definition typed a env w := check 32 env [] (g a) (word w) a.
Definition old a := [node a 19 [7];node a 29 [];bare;node a 7 []].
Definition alt a := [node a 19 [7];node a 7 [];bare;node a 29 []].
Definition more a := [req a 41 [19;29;19];req a 3 [41;7]].
Definition add a env := node a 3 [41;7]::node a 41 [19;29;19]::env.`)
const shapes = [[], ['B']]
for (let size=2;size<=5;size++) {
  const xs=[]
  for (let i=1;i<size;i++)
    for (const l of shapes[i]) for (const r of shapes[size-i])
      xs.push('(ar '+l+' '+r+')')
  shapes.push(xs)
}
const trees=shapes.flat()
assert.equal(trees.length,23)
for (const [i,tree] of trees.entries()) {
  const a='domain'+i
  console.log('Definition '+a+' := '+tree+'.')
  const test=(tag,prop)=>console.log('Example '+tag+'_'+i+' : '+prop.replaceAll('@',a)+
    '.\nProof. vm_compute. reflexivity. Qed.')
  test('old_order','check_declarations 32 [] [req @ 7 [];other;req @ 29 [];req @ 19 [7]]=Accept (old @)')
  test('alt_order','check_declarations 32 [] [req @ 29 [];other;req @ 7 [];req @ 19 [7]]=Accept (alt @)')
  for (const prefix of ['old','alt']) {
    const env='('+prefix+' @)'
    test(prefix+'_extend','check_declarations 32 '+env+' (more @)=Accept (add @ '+env+')')
    test(prefix+'_type','typed @ (add @ '+env+') [3]=Accept tt')
    test(prefix+'_run','observe @ 32 (add @ '+env+') [3]=Accept x')
    test(prefix+'_forward','check_declarations 32 '+env+' (rev (more @))=Reject UnknownConstant')
    test(prefix+'_fresh','check_declarations 32 '+env+' [req @ 103 []]=Reject DuplicateDeclaration')
    test(prefix+'_early','check_declarations 1 '+env+' (more @)=Decline OutOfFuel')
  }
}
