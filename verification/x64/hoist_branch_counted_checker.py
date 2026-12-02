#!/usr/bin/env python3
"""Retain shared context and returned-count threading in actual non-note arms."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode AguaLHoistCountedCalls
 AguaCheckerHoistPairChildren AguaCheckerHoistOtherChildren AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
'''
 specs=[
  ('app','left right','NodeApp left right','[left;right]','checker_hoist_app_children','left right','[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]]','v2',['First','Second']),
  ('lam','left right','NodeLam left right','[left;right]','checker_hoist_lam_children','left right','[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]]','v2',['First','Second']),
  ('forall','left right','NodeForall left right','[left;right]','checker_hoist_forall_children','left right','[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]]','v2',['First','Second']),
  ('fvar','name ty','NodeFvar name ty','[ty]','checker_hoist_fvar_child','name ty','[childValues[childLast[Child[Values Last]]]]','childValues',['Child']),
  ('let','ty value body','NodeLet ty value body','[ty;value;body]','checker_hoist_let_children','ty value body','[v1[a1[v2[a2[v3[a3[First[Second[Third[Values[Last Frame]]]]]]]]]]]','v3',['First','Second','Third'])]
 for name,args,node,keys,lemma,fields,pattern,returned,calls in specs:
  text+=f'''Theorem checker_hoist_{name}_counted fuel s {args} signal final:
 physicalExprView(heap s)(locals s 0)=Some({node})->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_{name}" s signal final->
 exists count,signal=Returned[count]/\\
 AguaLHoistCountedCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(sub(locals s 6)(W 1)){keys}(locals s 5)(heap s)count(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some({node}))by(rewrite Memory;exact View).
 destruct({lemma} fuel start(locals s 0){fields}(locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)
 (sub(locals s 6)(W 1))returned last StartView Call)as{pattern}.
 exists(walkCount {returned});split;[rewrite Values in Signal;exact Signal|].
 subst final last;cbn[heap setLoc];rewrite <-Memory.
'''
  for i,call in enumerate(calls):
   constructor='single'if i==len(calls)-1 else'next'
   tail=f'exact {call}'if constructor=='single'else f'[exact {call}|]'
   text+=f' match type of {call} with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistCountedCalls.{constructor} with(start:=before);{tail} end.\n'
  text+=f'Qed.\nPrint Assumptions checker_hoist_{name}_counted.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchCounted.v').write_text(text)
 print('Generated exact shared arguments and returned-count threading for five original arms.')
if __name__=='__main__':main()
