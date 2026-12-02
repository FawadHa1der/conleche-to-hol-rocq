#!/usr/bin/env python3
"""Connect the literal closure entry to the exact bounded source closure."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import Syntax SourceHoistWalk SourceHoistIndex SourceHoistTargetBounds SourceHoistKnowledge
 SourceHoistClosureTwin SourceHoistPushInvariant SourceHoistNoteEdges X64Words AguaL AguaLArenaMemory
 AguaLHoistNoteState AguaLHoistTargetArray AguaLHoistNoteDecision AguaLHoistEnvironment AguaLHoistExecutionState
 AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistClosureEntry AguaLHoistClosureInit AguaLHoistCloseStepResult
 AguaCheckerHoistClosureEntry AguaCheckerHoistCloseSource AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistNoteState AguaLHoistTargetArray AguaLHoistEnvironment
 AguaLHoistExecutionState AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistClosureEntry AguaLHoistCloseStepResult.
Open Scope string_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_hoist_closure_source names levels lists graph nameTable order target stack total declarations
 fuel index root sourceIndex sourceRoot targets s values final table seen:
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap s)->
 Ready graph nameTable table seen(heap s)->NoteState(heap s)target stack total(W 0)targets[]->
 SourceHoistTargetBounds.TargetBelow(Datatypes.S sourceIndex)targets->
 U index=Z.of_nat sourceIndex->U root=Z.of_nat sourceRoot->
 (sourceIndex<List.length declarations)%nat->(sourceRoot<List.length declarations)%nat->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"hoist_closure"[index;root;order;target;stack]s=Ok(values,final)->
 exists finalTargets finalTable finalSeen,values=[W 0]/\locals final=locals s/\
 finalTargets=SourceHoistWalk.walk sourceIndex(SourceHoistIndex.degree declarations sourceIndex)(SourceHoistIndex.edges declarations sourceIndex)targets[sourceRoot]/\
 Environment names levels lists graph nameTable(SourceHoistIndex.build declarations)order target total declarations(heap final)/\
 Ready graph nameTable finalTable finalSeen(heap final)/\NoteState(heap final)target stack total(W 0)finalTargets[]/\
 HoistFrame(heap s)(heap final)/\Outside target stack total(heap s)(heap final)/\
 (forall address,address<>W 73->address<>W 74->readWord(heap final)(tier0 1)address=readWord(heap s)(tier0 1)address).
Proof.
 intros Env Ready State Below Index Root IndexBound RootBound Call.
 pose proof Env as EnvFields;destruct EnvFields as[Names Lists Observed Params Meaning Bounded Rows Total Order].
 pose proof(state_total _ _ _ _ _ _ _ State)as TargetTotal.
 assert(Length:List.length targets=List.length declarations)by(apply Nat2Z.inj;rewrite <-TargetTotal,<-Total;reflexivity).
 assert(SourceBound:(sourceIndex<List.length targets)%nat)by(rewrite Length;exact IndexBound).
 assert(PositionBound:(sourceRoot<List.length targets)%nat)by(rewrite Length;exact RootBound).
 pose proof(state_targets _ _ _ _ _ _ _ State)as Targets.
 pose proof(state_workspace _ _ _ _ _ _ _ State)as Geometry.
 assert(RootWord:root=W(Z.of_nat sourceRoot))by(rewrite <-Root;symmetry;apply W_U).
 destruct(nth_error targets sourceRoot)as[slot|]eqn:Found;[|apply nth_error_None in Found;lia].
 pose proof(AguaLHoistNoteDecision.target_zero(heap s)target targets sourceRoot slot Targets Found)as Zero;rewrite <-RootWord in Zero.
 destruct(checker_hoist_closure_trace fuel index root order target stack s values final Call)
 as[Locals[[Nonzero[Values Final]]|[Empty[innerFuel[start[returned[after[Heap[Loop[Values Final]]]]]]]]]].
 - assert(Known:SourceHoistKnowledge.Known targets sourceRoot).
   { destruct slot as[prior|];[exists prior;exact Found|].
     exfalso;apply Nonzero;apply X64Words.eqb_spec;exact Zero. }
   exists targets,table,seen;split;[exact Values|split;[exact Locals|split]].
   + symmetry;apply AguaLHoistClosureInit.source_skip;assumption.
   + rewrite Final;split;[exact Env|split;[exact Ready|split;[exact State|split;[apply AguaLHoistFrame.refl|split;[apply AguaLHoistNoteOutside.refl|]]]]].
     intros address First Second;reflexivity.
 - assert(Fresh:nth_error targets sourceRoot=Some None).
   { rewrite Empty,X64Words.eqb_refl in Zero;destruct slot;[discriminate|exact Found]. }
   pose proof(AguaLHoistClosureInit.frame(heap s)index root target stack)as InitialFrame.
   assert(InitialOutside:Outside target stack total(heap s)(entryMemory(heap s)index root target stack)).
   { apply AguaLHoistClosureInit.outside;[exact Geometry|rewrite TargetTotal;lia|rewrite Root,TargetTotal;lia]. }
   pose proof(AguaLHoistEnvironment.frame names levels lists graph nameTable(SourceHoistIndex.build declarations)order target stack total declarations
    (heap s)(entryMemory(heap s)index root target stack)Env InitialFrame InitialOutside)as InitialEnv.
   pose proof(AguaLHoistClosureInit.ready graph nameTable table seen(heap s)index root target stack Ready)as InitialReady.
   pose proof(AguaLHoistClosureInit.state(heap s)index root target stack total sourceIndex sourceRoot targets Geometry TargetTotal Targets Index Root SourceBound PositionBound)as InitialState.
   destruct(checker_hoist_close_go_source names levels lists graph nameTable(SourceHoistIndex.build declarations)order target stack total declarations
    innerFuel index(W 1)sourceIndex(SourceHoistWalk.mark sourceRoot sourceIndex targets)[sourceRoot]start returned after table seen
    ltac:(rewrite Heap;exact InitialEnv)ltac:(rewrite Heap;exact InitialReady)ltac:(rewrite Heap;exact InitialState)Index IndexBound Loop)
   as[finalTargets[finalTable[finalSeen[Returned[LoopLocals[Push[FinalEnv[FinalReady[FinalState[Frame[Outside Controls]]]]]]]]]]].
   assert(Exact:finalTargets=SourceHoistWalk.walk sourceIndex(SourceHoistIndex.degree declarations sourceIndex)(SourceHoistIndex.edges declarations sourceIndex)targets[sourceRoot]).
   { change(finalTargets=SourceHoistWalk.walk sourceIndex(SourceHoistIndex.degree declarations sourceIndex)
      (SourceHoistPushInvariant.Edges(SourceHoistIndex.build declarations)sourceIndex(Dependencies declarations))targets[sourceRoot]).
     apply(SourceHoistClosureTwin.against_walk(SourceHoistIndex.build declarations)sourceIndex(Dependencies declarations)targets sourceRoot finalTargets(SourceHoistIndex.degree declarations sourceIndex)).
     - rewrite Length;exact Bounded.
     - exact Below.
     - exact PositionBound.
     - exact Fresh.
     - intros current Bound;change(List.length(SourceHoistIndex.edges declarations sourceIndex current)<=SourceHoistIndex.degree declarations sourceIndex)%nat.
       apply SourceHoistIndex.edges_length;rewrite <-Length;exact Bound.
     - exact Push. }
   rewrite Returned in Values;cbn[hd]in Values;rewrite Heap in Frame,Outside,Controls.
   exists finalTargets,finalTable,finalSeen;split;[exact Values|split;[exact Locals|split;[exact Exact|]]].
   rewrite Final;split;[exact FinalEnv|split;[exact FinalReady|split;[exact FinalState|split]]].
   + eapply AguaLHoistFrame.trans;[exact InitialFrame|exact Frame].
   + split;[eapply AguaLHoistNoteOutside.trans;[exact InitialOutside|exact Outside]|].
     intros address First Second;rewrite(Controls address First Second);apply AguaLHoistClosureInit.control.
Qed.
Print Assumptions checker_hoist_closure_source.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerHoistClosureSource.v').write_text(TEXT)
 print('Generated literal closure entry to exact source walk correspondence.')
if __name__=='__main__':main()
