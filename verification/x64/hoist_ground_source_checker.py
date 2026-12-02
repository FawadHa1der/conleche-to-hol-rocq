#!/usr/bin/env python3
"""Connect the actual dependency-name traversal to the ordered source fold."""
import argparse
import hashlib
from pathlib import Path
from grow_clear_checker import ROOT, SOURCE_SHA

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistTargets SourceHoistTargetBounds SourceHoistGroundSuffix
 X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLHoistIndexGet AguaLHoistSourceIndex
 AguaLHoistGroundLoop AguaLHoistGroundVector AguaLHoistGroundAction AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside AguaCheckerHoistIndexGet
 AguaCheckerHoistGroundAction AguaCheckerHoistGroundLoop AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontNameMeaning AguaLHoistIndexGet AguaLHoistSourceIndex
 AguaLHoistGroundLoop AguaLHoistGroundVector AguaLHoistGroundAction AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem checker_hoist_ground_run_source names levels lists graph nameTable order target stack total declarations
 index base count grounds position before after:
 GroundRun AguaCheckerSourceProgram "hoist_ix" "hoist_closure" index base count order target stack position before after->
 forall sourceIndex sourcePosition targets table seen,
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total(W 0)targets[]->
 GroundVector before base count stack total grounds->
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets->
 U index=Z.of_nat sourceIndex->U position=Z.of_nat sourcePosition->(sourceIndex<List.length declarations)%nat->
 exists finalTable finalSeen,
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations after/\
 Ready graph nameTable finalTable finalSeen after/\
 NoteState after target stack total(W 0)(fold_left(SourceHoistTargets.ground declarations sourceIndex)(skipn sourcePosition grounds)targets)[]/\
 GroundVector after base count stack total grounds/\
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)
  (fold_left(SourceHoistTargets.ground declarations sourceIndex)(skipn sourcePosition grounds)targets)/\
 HoistFrame before after/\Outside target stack total before after/\
 (forall address,address<>W 73->address<>W 74->readWord after(tier0 1)address=readWord before(tier0 1)address).
Proof.
 intro Trace;induction Trace as[position m Done|position m fuel start found afterIndex middle final Earlier Heap Lookup Action Tail IH];
 intros sourceIndex sourcePosition targets table seen Env Ready State Vector Below Index Position Bound.
 - assert(Finished:(List.length grounds<=sourcePosition)%nat).
   { pose proof(vector_count _ _ _ _ _ _ Vector)as Count;rewrite Count,Position in Done;lia. }
   rewrite(SourceHoistGroundSuffix.finished declarations sourceIndex grounds sourcePosition targets Finished).
   exists table,seen;split;[exact Env|split;[exact Ready|split;[exact State|split;[exact Vector|split;[exact Below|split;[apply AguaLHoistFrame.refl|split;[apply AguaLHoistNoteOutside.refl|]]]]]]].
   intros address First Second;reflexivity.
 - assert(PositionBound:(sourcePosition<List.length grounds)%nat).
   { pose proof(vector_count _ _ _ _ _ _ Vector)as Count;rewrite Count,Position in Earlier;lia. }
   destruct(nth_error grounds sourcePosition)as[name|]eqn:Found.
   2:{ apply nth_error_None in Found;lia. }
   pose proof(AguaLHoistGroundVector.read m base count stack total grounds position sourcePosition name Vector Position Found)as Meaning.
   pose proof(proj1(proj2(proj2 Ready)))as Relation.
   destruct(checker_hoist_ix_source fuel start(readWord m(tier0 200)(add base position))found afterIndex nameTable
    ltac:(rewrite Heap;exact Relation)(name_allowed m _ name Meaning)Lookup)as[FoundWords IndexState].
   subst found afterIndex;cbn[hd]in Action;rewrite Heap in Action.
   destruct(checker_hoist_ground_action names levels lists graph nameTable order target stack total declarations
    index sourceIndex targets(readWord m(tier0 200)(add base position))name m middle table seen
    Env Ready State Below Index Bound Meaning Action)
   as[nextTable[nextSeen[NextEnv[NextReady[NextState[NextBelow[Frame[Outside Controls]]]]]]]].
   assert(NextVector:GroundVector middle base count stack total grounds).
   { eapply AguaLHoistGroundVector.frame;[exact(environment_names _ _ _ _ _ _ _ _ _ _ _ Env)|exact Frame|exact Outside|exact Vector]. }
   assert(NextPosition:U(add position(W 1))=Z.of_nat(Datatypes.S sourcePosition)).
   { rewrite add_unsigned,Position;assert(One:U(W 1)=1)by reflexivity;rewrite One.
     rewrite Z.mod_small;[lia|pose proof(U_range count);rewrite <-Position;lia]. }
   destruct(IH sourceIndex(Datatypes.S sourcePosition)(SourceHoistTargets.ground declarations sourceIndex targets name)
    nextTable nextSeen NextEnv NextReady NextState NextVector NextBelow Index NextPosition Bound)
   as[finalTable[finalSeen[FinalEnv[FinalReady[FinalState[FinalVector[FinalBelow[FinalFrame[FinalOutside FinalControls]]]]]]]]].
   rewrite(SourceHoistGroundSuffix.fold_step declarations sourceIndex grounds sourcePosition name targets Found).
   exists finalTable,finalSeen;split;[exact FinalEnv|split;[exact FinalReady|split;[exact FinalState|split;[exact FinalVector|split;[exact FinalBelow|split]]]]].
   + eapply AguaLHoistFrame.trans;[exact Frame|exact FinalFrame].
   + split;[eapply AguaLHoistNoteOutside.trans;[exact Outside|exact FinalOutside]|].
     intros address First Second;rewrite(FinalControls address First Second);exact(Controls address First Second).
Qed.
Print Assumptions checker_hoist_ground_run_source.
Theorem checker_hoist_ground_source names levels lists graph nameTable order target stack total declarations
 fuel index sourceIndex base count grounds targets s values final table seen:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NoteState(heap s)target stack total(W 0)targets[]->
 GroundVector(heap s)base count stack total grounds->
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps"
  [index;base;count;W 0;order;target;stack]s=Ok(values,final)->
 exists finalTable finalSeen,values=[W 0]/\locals final=locals s/\
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap final)/\
 Ready graph nameTable finalTable finalSeen(heap final)/\
 NoteState(heap final)target stack total(W 0)(fold_left(SourceHoistTargets.ground declarations sourceIndex)grounds targets)[]/\
 GroundVector(heap final)base count stack total grounds/\
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)(fold_left(SourceHoistTargets.ground declarations sourceIndex)grounds targets)/\
 HoistFrame(heap s)(heap final)/\Outside target stack total(heap s)(heap final)/\
 (forall address,address<>W 73->address<>W 74->readWord(heap final)(tier0 1)address=readWord(heap s)(tier0 1)address).
Proof.
 intros Env Ready State Vector Below Index Bound Call.
 destruct(checker_hoist_ground_loop_trace fuel index base count(W 0)order target stack s values final Call)as[Values[Locals Trace]].
 destruct(checker_hoist_ground_run_source names levels lists graph nameTable order target stack total declarations
  index base count grounds(W 0)(heap s)(heap final)Trace sourceIndex 0 targets table seen
  Env Ready State Vector Below Index eq_refl Bound)as[finalTable[finalSeen Result]].
 exists finalTable,finalSeen;exact(conj Values(conj Locals Result)).
Qed.
Print Assumptions checker_hoist_ground_source.
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    source = ROOT / 'con-agua-hol-light/artifact/staged/checker.prog'
    if hashlib.sha256(source.read_bytes()).hexdigest() != SOURCE_SHA:
        raise ValueError('pinned source changed')
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistGroundRunSource.v').write_text(TEXT)
    print('Generated ordered actual dependency trace to source fold correspondence.')


if __name__ == '__main__':
    main()
