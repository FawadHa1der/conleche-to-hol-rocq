#!/usr/bin/env python3
"""Connect actual recognized-operation calls to the exact source ground fold."""
import argparse
from pathlib import Path

TEXT = r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax NatOperationChecks SourceHoistIndex SourceHoistTargets SourceHoistTargetBounds
 X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLArenaNameGraph AguaLFrontNameMeaning AguaLRomNamesPins
 AguaLPrepFrontWriteMeaning AguaLHoistFrame AguaLHoistGroundVector AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLAllocationFrame AguaLAllocationReady AguaLAllocationEnvironment AguaLAllocationNoteState AguaLHoistOperationCalls
 AguaCheckerReservedNameValues AguaCheckerNatDepsGroundVector AguaCheckerNatDepsAllocation
 AguaCheckerHoistGroundRunSource AguaCheckerHoistPinsFrame AguaCheckerHoistEffects AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameStores AguaLFrontNameMeaning AguaLRomNamesPins
 AguaLPrepFrontWriteMeaning AguaLHoistFrame AguaLHoistGroundVector AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLAllocationFrame AguaLHoistOperationCalls.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add readWord.
Theorem checker_hoist_operation_calls names levels lists graph nameTable order target stack total declarations
 index sourceIndex query name targets before after table seen:
 Calls AguaCheckerSourceProgram "nat_op_deps" "hoist_deps" index query order target stack before after->
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total(W 0)targets[]->
 AguaLArenaNameGraph.nameScratchOpen names=false->NamesPinned before(W 1)checkerReservedPrimaryNames->
 FrontNameMeaning before query name->NatOperationChecks.natOpDeps name<>[]->
 U stack+U total<=U(frontier before)->
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->
 exists finalTable finalSeen,
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations after/\
 Ready graph nameTable finalTable finalSeen after/\
 NoteState after target stack total(W 0)
  (fold_left(SourceHoistTargets.ground declarations sourceIndex)(NatOperationChecks.natOpDeps name)targets)[]/\
 NamesPinned after(W 1)checkerReservedPrimaryNames/\U stack+U total<=U(frontier after)/\
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)
  (fold_left(SourceHoistTargets.ground declarations sourceIndex)(NatOperationChecks.natOpDeps name)targets)/\
 HoistFrame before after.
Proof.
 intros Calls;destruct Calls as[fuel start vector middle walkStart result final Deps Heap Walk].
 intros Env Ready State Closed Pins Query Nonempty Below Bounds Index Bound.
 pose proof(checker_nat_deps_allocation fuel query start vector middle Deps)as Allocation.
 destruct(checker_nat_deps_ground_vector names fuel query name start vector middle stack total
  (environment_names _ _ _ _ _ _ _ _ _ _ _ Env)Closed Pins Query Nonempty Below Deps)
  as[base[Vector[Ground[Locals[Frame[Stores MiddlePins]]]]]];subst vector.
 assert(OrderBelow:U order+U total<=U(frontier(heap start))).
 { pose proof(environment_order _ _ _ _ _ _ _ _ _ _ _ Env).
   pose proof(proj1(state_workspace _ _ _ _ _ _ _ State));pose proof(U_range total);lia. }
 pose proof(AguaLAllocationEnvironment.environment names levels lists graph nameTable(SourceHoistIndex.build declarations)
  order target total declarations(heap start)(heap middle)Allocation OrderBelow Env)as MiddleEnv.
 pose proof(AguaLAllocationReady.ready graph nameTable table seen(heap start)(heap middle)Allocation Ready)as MiddleReady.
 pose proof(AguaLAllocationNoteState.empty_stack(heap start)(heap middle)target stack total targets Allocation Below State)as MiddleState.
 assert(MiddleBelow:U stack+U total<=U(frontier(heap middle))).
 { pose proof(allocation_monotone _ _ Allocation);lia. }
 assert(WalkEnv:Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)
  order target total declarations(heap walkStart))by(rewrite Heap;exact MiddleEnv).
 assert(WalkReady:AguaLHoistExecutionState.Ready graph nameTable table seen(heap walkStart))by(rewrite Heap;exact MiddleReady).
 assert(WalkState:NoteState(heap walkStart)target stack total(W 0)targets[])by(rewrite Heap;exact MiddleState).
 assert(WalkVector:AguaLHoistGroundVector.GroundVector(heap walkStart)base
  (W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))stack total(NatOperationChecks.natOpDeps name))
  by(rewrite Heap;exact Ground).
 cbn[hd tl]in Walk.
 destruct(checker_hoist_ground_source names levels lists graph nameTable order target stack total declarations
  fuel index sourceIndex base(W(Z.of_nat(List.length(NatOperationChecks.natOpDeps name))))
  (NatOperationChecks.natOpDeps name)targets walkStart result final table seen
  WalkEnv WalkReady WalkState WalkVector Bounds Index Bound Walk)
  as[finalTable[finalSeen[Values[FinalLocals[FinalEnv[FinalReady[FinalState[FinalVector[FinalBounds[FinalFrame[Outside Controls]]]]]]]]]]].
 exists finalTable,finalSeen;split;[exact FinalEnv|split;[exact FinalReady|split;[exact FinalState|split]]].
 - eapply(checker_hoist_pins_names names "hoist_deps" fuel _ walkStart result final(W 1)checkerReservedPrimaryNames).
   + cbn[checkerHoistNames];repeat(first[left;reflexivity|right]).
   + rewrite Heap;exact Stores.
   + rewrite Heap;exact MiddlePins.
   + exact Walk.
 - split.
   + unfold frontier;rewrite(Controls(W 200)ltac:(discriminate)ltac:(discriminate)),Heap;exact MiddleBelow.
   + split;[exact FinalBounds|].
     rewrite Heap in FinalFrame;exact(AguaLHoistFrame.trans _ _ _ Frame FinalFrame).
Qed.
Print Assumptions checker_hoist_operation_calls.
'''

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / 'AguaCheckerHoistOperationCalls.v').write_text(TEXT)
    print('Generated actual operation call composition; no compiler invoked.')

if __name__ == '__main__':
    main()
