#!/usr/bin/env python3
"""Interpret the actual outer ground branch as the exact source ground step."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceHoistTargets SourceHoistTargetBounds X64Words AguaL AguaLArenaMemory
 AguaLPrepareUsedMeaning AguaLFrontNameMeaning AguaLHoistSourceIndex AguaLHoistIndexGet AguaLHoistIndexWords
 AguaLHoistGroundDecision AguaLHoistGroundAction AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLHoistFrame AguaLHoistNoteOutside AguaCheckerHoistClosureSource AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLPrepareUsedMeaning AguaLFrontNameMeaning AguaLHoistSourceIndex
 AguaLHoistIndexGet AguaLHoistIndexWords AguaLHoistGroundDecision AguaLHoistGroundAction AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistNoteState AguaLHoistFrame AguaLHoistNoteOutside.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_ground_action names levels lists graph nameTable order target stack total declarations
 index sourceIndex targets key name before after table seen:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total(W 0)targets[]->
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->FrontNameMeaning before key name->
 Action AguaCheckerSourceProgram "hoist_closure" index order target stack(indexResult nameTable key)before after->
 exists finalTable finalSeen,
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations after/\
 Ready graph nameTable finalTable finalSeen after/\
 NoteState after target stack total(W 0)(SourceHoistTargets.ground declarations sourceIndex targets name)[]/\
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)(SourceHoistTargets.ground declarations sourceIndex targets name)/\
 HoistFrame before after/\Outside target stack total before after/\
 (forall address,address<>W 73->address<>W 74->readWord after(tier0 1)address=readWord before(tier0 1)address).
Proof.
 intros Env Ready State Below Index Bound Name Run.
 pose proof Env as Fields;destruct Fields as[Names Lists Observed Params Meaning Bounded Rows Total Order].
 assert(Size:Z.of_nat(List.length declarations)<wordModulus)by(rewrite <-Total;exact(proj2(U_range total))).
 pose proof(state_total _ _ _ _ _ _ _ State)as TargetTotal.
 assert(Length:List.length targets=List.length declarations)by(apply Nat2Z.inj;rewrite <-TargetTotal,<-Total;reflexivity).
 pose proof(AguaLHoistGroundDecision.source_guard before nameTable(SourceHoistIndex.build declarations)key name index sourceIndex(List.length declarations)
 Meaning Name Bounded Index Bound Size)as Guard.
 assert(FinalBelow:SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)(SourceHoistTargets.ground declarations sourceIndex targets name)).
 { apply SourceHoistTargetBounds.ground;try assumption;lia. }
 destruct(AguaLHoistGroundAction.cases _ _ _ _ _ _ _ _ _ Run)as[[Inactive Same]|[Active[fuel[start[values[final[Heap[Final Call]]]]]]]].
 - assert(Unchanged:SourceHoistTargets.ground declarations sourceIndex targets name=targets).
   { unfold SourceHoistTargets.ground;rewrite Guard in Inactive;destruct(SourceHoistIndex.get(SourceHoistIndex.build declarations)name);[rewrite Inactive|];reflexivity. }
   subst after;rewrite Unchanged in *;exists table,seen;split;[exact Env|split;[exact Ready|split;[exact State|split;[exact FinalBelow|split;[apply AguaLHoistFrame.refl|split;[apply AguaLHoistNoteOutside.refl|]]]]]].
   intros address First Second;reflexivity.
 - rewrite Guard in Active;destruct(SourceHoistIndex.get(SourceHoistIndex.build declarations)name)as[position|]eqn:Found;[|discriminate].
   pose proof(Bounded name position Found)as PositionBound.
   assert(Position:U(sub(indexResult nameTable key)(W 1))=Z.of_nat position).
   { rewrite(lookup_meaning before nameTable(SourceHoistIndex.build declarations)key name Meaning Name),Found,encoded_predecessor.
     apply(preparation_index_unsigned total position);rewrite Total;lia. }
   destruct(checker_hoist_closure_source names levels lists graph nameTable order target stack total declarations
    fuel index(sub(indexResult nameTable key)(W 1))sourceIndex position targets start values final table seen
    ltac:(rewrite Heap;exact Env)ltac:(rewrite Heap;exact Ready)ltac:(rewrite Heap;exact State)Below Index Position Bound PositionBound Call)
   as[finalTargets[finalTable[finalSeen[Values[Locals[Exact[FinalEnv[FinalReady[FinalState[Frame[Outside Controls]]]]]]]]]]].
   assert(Target:finalTargets=SourceHoistTargets.ground declarations sourceIndex targets name).
   { unfold SourceHoistTargets.ground;rewrite Found,Active;exact Exact. }
   rewrite Target in FinalState;rewrite Heap,Final in Frame,Outside,Controls;rewrite Final in FinalEnv,FinalReady,FinalState.
   exists finalTable,finalSeen;exact(conj FinalEnv(conj FinalReady(conj FinalState(conj FinalBelow(conj Frame(conj Outside Controls)))))).
Qed.
Print Assumptions checker_hoist_ground_action.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistGroundAction.v').write_text(TEXT)
 print('Generated actual ground-branch to source ground-step correspondence.')
if __name__=='__main__':main()
