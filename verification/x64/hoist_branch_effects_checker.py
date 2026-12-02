#!/usr/bin/env python3
"""Compose all actual constructor branches into direct notes and counted children."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistWalkTailCode AguaLHoistHandleModel AguaLHoistDirectWords AguaLHoistNotesFold AguaLHoistCountedCalls
 AguaCheckerHoistBranchCounted AguaCheckerHoistBranchNoteEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLHoistMemoRelation AguaLHoistWalkTailCode AguaLHoistDirectWords AguaLHoistNotesFold.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_branch_effects fuel s node signal final table:
 HoistSparseRelation(MemoSchema 76(W 75))(heap s)table->
 physicalExprView(heap s)(locals s 0)=Some node->
 branchResult AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)node s signal final->
 exists count,signal=Returned[count]/\
 AguaLHoistCountedCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)
 (locals s 1)(locals s 2)(locals s 3)(locals s 4)(sub(locals s 6)(W 1))(AguaLHoistHandleModel.children node)
 (fst(notes table(locals s 1)(locals s 2)(locals s 3)(locals s 4)(directWords node)(locals s 5)(heap s)))
 (snd(notes table(locals s 1)(locals s 2)(locals s 3)(locals s 4)(directWords node)(locals s 5)(heap s)))count(heap final).
Proof.
 intros Relation View Branch;destruct node;cbn[branchResult]in Branch;cbn[directWords AguaLHoistHandleModel.children notes fst snd].
 all:try solve[destruct Branch as[Signal Memory];exists(locals s 5);split;[exact Signal|rewrite Memory;constructor]].
 all:try solve[first[solve[eapply checker_hoist_fvar_counted;eassumption]|solve[eapply checker_hoist_app_counted;eassumption]|
 solve[eapply checker_hoist_lam_counted;eassumption]|solve[eapply checker_hoist_forall_counted;eassumption]|solve[eapply checker_hoist_let_counted;eassumption]]].
 - exact(checker_hoist_const_note_effect fuel s _ _ signal final table Relation View Branch).
 - exact(checker_hoist_proj_note_effect fuel s _ _ _ signal final table Relation View Branch).
Qed.
Print Assumptions checker_hoist_branch_effects.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchEffects.v').write_text(TEXT)
 print('Generated every original constructor branch as exact direct notes plus count-threaded children.')
if __name__=='__main__':main()
