#!/usr/bin/env python3
"""Project the exact non-note constructor arms to their actual child call order."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode
 AguaLHoistHandleModel AguaLHoistChildrenCalls AguaLHoistNoteKeys
 AguaCheckerHoistPairChildren AguaCheckerHoistOtherChildren AguaCheckerHoistNoteSeen AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistPairCode AguaLHoistPairTrace AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_app_calls fuel s left right signal final:
 physicalExprView(heap s)(locals s 0)=Some(NodeApp left right)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_app" s signal final->
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children(NodeApp left right))(heap s)(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeApp left right))by(rewrite Memory;exact View).
 destruct(checker_hoist_app_children fuel start(locals s 0) left right (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1)) returned last StartView Call)as[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]].
 subst final last;cbn[heap setLoc AguaLHoistHandleModel.children];rewrite <-Memory.
 match type of First with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.next with(start:=before);[exact First|]end.
 match type of Second with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.single with(start:=before);exact Second end.
Qed.
Theorem checker_hoist_lam_calls fuel s left right signal final:
 physicalExprView(heap s)(locals s 0)=Some(NodeLam left right)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_lam" s signal final->
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children(NodeLam left right))(heap s)(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeLam left right))by(rewrite Memory;exact View).
 destruct(checker_hoist_lam_children fuel start(locals s 0) left right (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1)) returned last StartView Call)as[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]].
 subst final last;cbn[heap setLoc AguaLHoistHandleModel.children];rewrite <-Memory.
 match type of First with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.next with(start:=before);[exact First|]end.
 match type of Second with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.single with(start:=before);exact Second end.
Qed.
Theorem checker_hoist_forall_calls fuel s left right signal final:
 physicalExprView(heap s)(locals s 0)=Some(NodeForall left right)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_forall" s signal final->
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children(NodeForall left right))(heap s)(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeForall left right))by(rewrite Memory;exact View).
 destruct(checker_hoist_forall_children fuel start(locals s 0) left right (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1)) returned last StartView Call)as[v1[a1[v2[a2[First[Second[Values[Last Frame]]]]]]]].
 subst final last;cbn[heap setLoc AguaLHoistHandleModel.children];rewrite <-Memory.
 match type of First with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.next with(start:=before);[exact First|]end.
 match type of Second with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.single with(start:=before);exact Second end.
Qed.
Theorem checker_hoist_fvar_calls fuel s name ty signal final:
 physicalExprView(heap s)(locals s 0)=Some(NodeFvar name ty)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_fvar" s signal final->
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children(NodeFvar name ty))(heap s)(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeFvar name ty))by(rewrite Memory;exact View).
 destruct(checker_hoist_fvar_child fuel start(locals s 0) name ty (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1)) returned last StartView Call)as[childValues[childLast[Child[Values Last]]]].
 subst final last;cbn[heap setLoc AguaLHoistHandleModel.children].
 rewrite <-Memory;change(AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)[ty]
 (heap(pairState false(State(heap start)(localsInit[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;sub(locals s 6)(W 1)]))))(heap childLast)).
 eapply AguaLHoistChildrenCalls.single;exact Child.
Qed.
Theorem checker_hoist_let_calls fuel s ty value body signal final:
 physicalExprView(heap s)(locals s 0)=Some(NodeLet ty value body)->
 branchCall AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_let" s signal final->
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children(NodeLet ty value body))(heap s)(heap final).
Proof.
 intros View[start[returned[last[Memory[Arguments[Call[Signal Final]]]]]]].
 assert(StartView:physicalExprView(heap start)(locals s 0)=Some(NodeLet ty value body))by(rewrite Memory;exact View).
 destruct(checker_hoist_let_children fuel start(locals s 0) ty value body (locals s 1)(locals s 2)(locals s 3)(locals s 4)(locals s 5)(sub(locals s 6)(W 1)) returned last StartView Call)as[v1[a1[v2[a2[v3[a3[First[Second[Third[Values[Last Frame]]]]]]]]]]].
 subst final last;cbn[heap setLoc AguaLHoistHandleModel.children];rewrite <-Memory.
 match type of First with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.next with(start:=before);[exact First|]end.
 match type of Second with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.next with(start:=before);[exact Second|]end.
 match type of Third with invoke _ _ _ _ ?before=Ok(_,_)=>eapply AguaLHoistChildrenCalls.single with(start:=before);exact Third end.
Qed.
Print Assumptions checker_hoist_app_calls.
Print Assumptions checker_hoist_lam_calls.
Print Assumptions checker_hoist_forall_calls.
Print Assumptions checker_hoist_fvar_calls.
Print Assumptions checker_hoist_let_calls.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchCalls.v').write_text(TEXT)
 print('Generated exact non-note arm child-call sequences.')
if __name__=='__main__':main()
