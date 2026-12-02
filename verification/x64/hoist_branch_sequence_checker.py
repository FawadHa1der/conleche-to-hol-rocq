#!/usr/bin/env python3
"""Compose all actual constructor branches into observed recursive call sequences."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaExprObservation AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistExprFrame AguaLHoistWalkTailCode
 AguaLHoistHandleModel AguaLHoistChildrenCalls AguaLHoistExecutionState
 AguaCheckerHoistBranchCalls AguaCheckerHoistBranchNoteCalls AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaExprObservation AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistWalkTailCode
 AguaLHoistExecutionState.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_branch_sequence fuel s node signal final graph table nameTable seen:
 Ready graph nameTable table seen(heap s)->physicalExprView(heap s)(locals s 0)=Some node->
 branchResult AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)node s signal final->
 exists initial,Ready graph nameTable table seen initial/\
 AguaLHoistChildrenCalls.Calls AguaCheckerSourceProgram(Nat.pred fuel)(AguaLHoistHandleModel.children node)initial(heap final).
Proof.
 intros State View Branch;destruct State as[Seen[Meaning[Names Observed]]];destruct node;cbn[branchResult]in Branch.
 all:try(destruct Branch as[Signal Memory];exists(heap s);split;[exact(conj Seen(conj Meaning(conj Names Observed)))|rewrite Memory;constructor]).
 all:try(exists(heap s);split;[exact(conj Seen(conj Meaning(conj Names Observed)))|
 first[eapply checker_hoist_fvar_calls;eassumption|eapply checker_hoist_app_calls;eassumption|eapply checker_hoist_lam_calls;eassumption|eapply checker_hoist_forall_calls;eassumption|eapply checker_hoist_let_calls;eassumption]]).
 - destruct(checker_hoist_const_calls fuel s _ _ signal final table nameTable Seen Names View Branch)
   as[initial[NewSeen[NewNames[Frame Calls]]]].
   exists initial;split;[|exact Calls];exact(conj NewSeen(conj Meaning(conj NewNames(AguaLHoistExprFrame.observed _ _ _ Frame Observed)))).
 - destruct(checker_hoist_proj_calls fuel s _ _ _ signal final table nameTable Seen Names View Branch)
   as[initial[NewSeen[NewNames[Frame Calls]]]].
   exists initial;split;[|exact Calls];exact(conj NewSeen(conj Meaning(conj NewNames(AguaLHoistExprFrame.observed _ _ _ Frame Observed)))).
Qed.
Print Assumptions checker_hoist_branch_sequence.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistBranchSequence.v').write_text(TEXT)
 print('Generated complete observed branch call-sequence correspondence.')
if __name__=='__main__':main()
