#!/usr/bin/env python3
"""Derive finite graph-handle runs from the actual recursive hoist interpreter."""
import argparse, hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA
TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Wf_nat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistExprFrame AguaLHoistHandleModel AguaLHoistSourceView
 AguaLHoistExecutionState AguaLHoistWalkTailCode AguaCheckerHoistWalkExecution AguaCheckerHoistBranchSequence AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistExecutionState AguaLHoistWalkTailCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram U W.
Theorem checker_hoist_walk_model names levels lists graph nameTable fuel:
 WalkSound AguaCheckerSourceProgram fuel names levels lists graph nameTable.
Proof.
 induction fuel using lt_wf_ind;unfold WalkSound.
 intros key expression s index current target stack count limit values final table seen accumulated Expression State Call.
 destruct fuel as[|fuel].
 { unfold invoke in Call;destruct(lookup AguaCheckerSourceProgram "hoist_walk");discriminate. }
 destruct State as[Seen[Meaning[Names Observed]]].
 destruct(AguaLHoistSourceView.source_view names levels lists graph key expression Expression)
 as[node[added[expressions[View[Direct[Children[References Smaller]]]]]]].
 assert(Physical:physicalExprView(heap s)key=Some node)by(rewrite(expr_view_readback graph(heap s)key Observed);exact View).
 destruct(checker_hoist_walk_execution names levels lists graph expression node(Datatypes.S fuel)s key index current target stack count limit
 table nameTable seen values final Expression Physical Seen Meaning Names Call)
 as[Frame[FinalNames[Limit[Hit|[Missing[next[signal[last[NextSeen[NextMeaning[NextNames[NextFrame[NextLocals[Branch[Values Final]]]]]]]]]]]]]]].
 - destruct Hit as[Member[Values Final]];subst final.
   exists table,seen,accumulated;split;[exact(conj Seen(conj Meaning(conj Names Observed)))|].
   apply AguaLHoistHandleModel.hit;apply AguaLHoistSeenMeaning.member;exact Member.
 - assert(NextReady:Ready graph nameTable(bindFront table key(W 1))(key::seen)(heap next)).
   { exact(conj NextSeen(conj NextMeaning(conj NextNames(AguaLHoistExprFrame.observed _ _ _ NextFrame Observed)))). }
   assert(NextPhysical:physicalExprView(heap next)(locals next 0)=Some node).
   { rewrite(NextLocals 0%nat ltac:(lia));change(physicalExprView(heap next)key=Some node).
     rewrite(AguaLHoistExprFrame.physical _ _ _ NextFrame);exact Physical. }
   destruct(checker_hoist_branch_sequence fuel next node signal last graph(bindFront table key(W 1))nameTable(key::seen)
   NextReady NextPhysical Branch)as[initial[Initial Calls]].
   destruct(AguaLHoistExecutionState.sequence AguaCheckerSourceProgram(Nat.pred fuel)names levels lists graph nameTable
   (H (Nat.pred fuel)ltac:(lia))(AguaLHoistHandleModel.children node)initial(heap last)Calls expressions
   (bindFront table key(W 1))(key::seen)(accumulated++added)Children Initial)
   as[finalTable[finalSeen[finalNames[LastReady Runs]]]].
   exists finalTable,finalSeen,finalNames;split.
   + subst final;exact LastReady.
   + eapply AguaLHoistHandleModel.fresh;[|exact View|exact Direct|exact Runs].
     intro Member;apply AguaLHoistSeenMeaning.member in Member;rewrite Member in Missing;discriminate.
Qed.
Print Assumptions checker_hoist_walk_model.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistWalkModel.v').write_text(TEXT)
 print('Generated actual recursive hoist-walk to finite handle-run theorem.')
if __name__=='__main__':main()
