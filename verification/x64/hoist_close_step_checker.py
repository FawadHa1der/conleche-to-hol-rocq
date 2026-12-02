#!/usr/bin/env python3
"""Connect an actual popped-record dependency call to its source worklist update."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistIndex SourceUsedConstants X64Words AguaL AguaLArenaMemory
 AguaLFrontDeclPushCode AguaLHoistNoteState AguaLHoistStackPop AguaLHoistOrderedRows AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistCloseGo AguaLHoistCloseStepResult AguaCheckerHoistDepsSourceOutside AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontDeclPushCode AguaLHoistNoteState AguaLHoistStackPop
 AguaLHoistOrderedRows AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistCloseGo AguaLHoistCloseStepResult.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_close_step names levels lists graph nameTable lookup order target stack total declarations
 fuel index count sourceIndex targets entries before start values after table seen:
 Environment names levels lists graph nameTable lookup order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total count targets entries->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->count<>W 0->heap start=before->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_deps_of"
 [stackKey before stack count;index;sourceRow before order(stackKey before stack count);target;stack;sub count(W 1)]start=Ok(values,after)->
 Result names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values(heap after).
Proof.
 intros Env Ready State Index IndexBound Nonzero Heap Call.
 pose proof Env as EnvFields;destruct EnvFields as[Names Lists Observed Params Meaning Bounded Rows Total Order].
 destruct(AguaLHoistStackPop.nonzero before target stack total count targets entries Nonzero State)as[rest[current Entries]];subst entries.
 destruct(AguaLHoistStackPop.pop before target stack total count targets rest current State)as[Key[CurrentValue[CurrentBound Popped]]].
 pose proof(state_total _ _ _ _ _ _ _ State)as TargetTotal.
 assert(Length:List.length targets=List.length declarations)by(apply Nat2Z.inj;rewrite <-TargetTotal,<-Total;reflexivity).
 assert(PositionBound:(current<List.length declarations)%nat)by(rewrite <-Length;exact CurrentBound).
 destruct(nth_error declarations current)as[declaration|]eqn:Found.
 2:{ apply nth_error_None in Found;lia. }
 destruct(AguaLHoistOrderedRows.selected levels before order declarations(W(Z.of_nat current))current declaration Rows CurrentValue Found)
 as[row[Address Row]].
 rewrite Key,Address in Call.
 assert(LookupBound:SourceHoistIndex.Bounded(List.length targets)lookup)by(rewrite Length;exact Bounded).
 assert(SourceBound:(sourceIndex<List.length targets)%nat)by(rewrite Length;exact IndexBound).
 destruct(checker_hoist_deps_source_outside names levels lists graph nameTable lookup fuel(W(Z.of_nat current))index row target stack(sub count(W 1))total
 sourceIndex current targets rest start values after table seen declaration
 ltac:(rewrite Heap;exact Names)ltac:(rewrite Heap;exact Lists)ltac:(rewrite Heap;exact Ready)
 ltac:(rewrite Heap;exact Row)ltac:(rewrite Heap;exact Meaning)LookupBound Index CurrentValue SourceBound CurrentBound
 ltac:(rewrite Heap;exact Popped)Call)
 as[finalCount[finalTable[finalSeen[references[Values[Locals[FinalReady[Frame[Membership Rest]]]]]]]]].
 cbv zeta in Rest;destruct Rest as[FinalState[Outside Controls]];rewrite Heap in Frame,Outside,Controls.
 eapply AguaLHoistCloseStepResult.result with(rest:=rest)(current:=current)(references:=references)
 (finalCount:=finalCount)(finalTable:=finalTable)(finalSeen:=finalSeen).
 - reflexivity.
 - exact Values.
 - intro name;unfold Dependencies;rewrite(nth_error_nth declarations current(DeclBasis BasisFalse)Found);exact(Membership name).
 - exact(AguaLHoistEnvironment.frame names levels lists graph nameTable lookup order target stack total declarations before(heap after)Env Frame Outside).
 - exact FinalReady.
 - exact FinalState.
 - exact Frame.
 - exact Outside.
 - exact Controls.
Qed.
Print Assumptions checker_hoist_close_step.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistCloseStep.v').write_text(TEXT)
 print('Generated actual popped-record dependency call to exact source worklist transition.')
if __name__=='__main__':main()
