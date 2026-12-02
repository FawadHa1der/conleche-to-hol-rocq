#!/usr/bin/env python3
"""Derive exact ordered physical note effects from actual recursive hoist execution."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.Wf_nat micromega.Lia.
From ConLeche Require Import Syntax X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistExprFrame AguaLHoistHandleModel AguaLHoistSourceView
 AguaLHoistExecutionState AguaLHoistWalkTailCode AguaLHoistDirectWords AguaLHoistKeyGroups AguaLHoistSeenOnly
 AguaLHoistNotesFold AguaLHoistNotesCongruence AguaLHoistNotesReady AguaLHoistWalkNotesState AguaLHoistCountedNotes
 AguaCheckerHoistWalkSeenOnly AguaCheckerHoistWalkDispatch AguaCheckerHoistBranchEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout AguaLFrontTableOverwrite
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprMeaningExtension AguaLArenaExprObservation AguaLArenaExprPhysicalReadback
 AguaLHoistMemoRelation AguaLHoistFrame AguaLHoistSeenMeaning AguaLHoistExecutionState AguaLHoistWalkTailCode
 AguaLHoistDirectWords AguaLHoistSeenOnly AguaLHoistNotesFold AguaLHoistWalkNotesState.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram U W.
Theorem checker_hoist_walk_notes names levels lists graph nameTable fuel:
 WalkNotesSound AguaCheckerSourceProgram fuel names levels lists graph nameTable.
Proof.
 induction fuel using lt_wf_ind;unfold WalkNotesSound.
 intros key expression s index current target stack count limit values final table seen accumulated Expression State Call.
 destruct fuel as[|fuel].
 { unfold invoke in Call;destruct(lookup AguaCheckerSourceProgram "hoist_walk");discriminate. }
 destruct State as[Seen[Meaning[Names Observed]]].
 destruct(AguaLHoistSourceView.source_view names levels lists graph key expression Expression)
 as[node[directNames[expressions[View[Direct[Children[References Smaller]]]]]]].
 assert(Physical:physicalExprView(heap s)key=Some node)by(rewrite(expr_view_readback graph(heap s)key Observed);exact View).
 destruct(checker_hoist_walk_prefix_seen_only names levels lists graph expression(Datatypes.S fuel)s key index current target stack count limit
 table nameTable seen values final Expression Seen Meaning Names Call)
 as[Limit[Hit|[Missing[next[signal[last[NextSeen[NextMeaning[NextNames[NextFrame[NextOnly[NextLocals[Tail[Values Final]]]]]]]]]]]]]].
 - destruct Hit as[Member[Values Final]];subst final.
   exists table,seen,[],[];rewrite app_nil_r;split;[exact(conj Seen(conj Meaning(conj Names Observed)))|split].
   + apply AguaLHoistHandleModel.hit;apply AguaLHoistSeenMeaning.member;exact Member.
   + split;[constructor|split;[exact Values|apply AguaLHoistSeenOnly.refl]].
 - assert(NextReady:Ready graph nameTable(bindFront table key(W 1))(key::seen)(heap next)).
   { exact(conj NextSeen(conj NextMeaning(conj NextNames(AguaLHoistExprFrame.observed _ _ _ NextFrame Observed)))). }
   assert(NextPhysical:physicalExprView(heap next)(locals next 0)=Some node).
   { rewrite(NextLocals 0%nat ltac:(lia));change(physicalExprView(heap next)key=Some node).
     rewrite(AguaLHoistExprFrame.physical _ _ _ NextFrame);exact Physical. }
   pose proof(checker_hoist_walk_tail node fuel next signal last NextPhysical Tail)as Branch.
   destruct(checker_hoist_branch_effects fuel next node signal last nameTable NextNames NextPhysical Branch)
   as[finalCount[Signal Trace]].
   rewrite(NextLocals 1%nat ltac:(lia)),(NextLocals 2%nat ltac:(lia)),(NextLocals 3%nat ltac:(lia)),
    (NextLocals 4%nat ltac:(lia)),(NextLocals 5%nat ltac:(lia)),(NextLocals 6%nat ltac:(lia))in Trace.
   cbn[localsInit nth]in Trace.
   pose proof(AguaLHoistNotesReady.ready graph nameTable(bindFront table key(W 1))(key::seen)
    (directWords node)index current target stack count(heap next)NextReady)as DirectReady.
   destruct(AguaLHoistCountedNotes.sequence AguaCheckerSourceProgram(Nat.pred fuel)names levels lists graph nameTable
    index current target stack(sub limit(W 1))(H (Nat.pred fuel)ltac:(lia))
    (AguaLHoistHandleModel.children node)_ _ finalCount(heap last)Trace expressions
    (bindFront table key(W 1))(key::seen)(accumulated++directNames)Children DirectReady)
   as[finalTable[finalSeen[childWords[childNames[LastReady[Runs[Decoded[Count LastFrame]]]]]]]].
   assert(CountNext:finalCount=fst(notes nameTable index current target stack(directWords node++childWords)count(heap next))).
   { rewrite AguaLHoistNotesFold.append;exact Count. }
   assert(FrameNext:SeenOnly(snd(notes nameTable index current target stack(directWords node++childWords)count(heap next)))(heap last)).
   { rewrite AguaLHoistNotesFold.append;exact LastFrame. }
   destruct(AguaLHoistNotesCongruence.ordered nameTable index current target stack(directWords node++childWords)count(heap s)(heap next)NextOnly)
   as[SameCount SameMemory].
   rewrite Signal in Values;cbn[retVal]in Values.
   exists finalTable,finalSeen,(directWords node++childWords),(directNames++childNames);split.
   + subst final;exact LastReady.
   + split.
     * rewrite app_assoc;eapply AguaLHoistHandleModel.fresh;[|exact View|exact Direct|exact Runs].
       intro Member;apply AguaLHoistSeenMeaning.member in Member;rewrite Member in Missing;discriminate.
     * split;[apply AguaLHoistKeyGroups.relation_append;[apply AguaLHoistDirectWords.source;exact Direct|exact Decoded]|split].
       -- rewrite <-SameCount,<-CountNext;exact Values.
       -- subst final;exact(AguaLHoistSeenOnly.trans _ _ _ SameMemory FrameNext).
Qed.
Print Assumptions checker_hoist_walk_notes.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistWalkNotes.v').write_text(TEXT)
 print('Generated whole actual recursive walk with ordered physical note words and exact count/memory effects.')
if __name__=='__main__':main()
