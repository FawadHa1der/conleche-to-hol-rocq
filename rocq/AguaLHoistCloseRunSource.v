(** Every successful literal close-loop trace executes the exact mark-at-push
    source worklist, retaining its physical state and complete environment. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import SourceHoistNoteFold SourceHoistPushWalk X64Words AguaL AguaLArenaMemory
 AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState AguaLHoistStackPop AguaLHoistFrame AguaLHoistNoteOutside
 AguaLHoistCloseGo AguaLHoistPairTrace AguaLHoistCloseStepResult.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLHoistEnvironment AguaLHoistExecutionState AguaLHoistNoteState
 AguaLHoistFrame AguaLHoistNoteOutside AguaLHoistCloseGo AguaLHoistPairTrace AguaLHoistCloseStepResult.
Unset Implicit Arguments.
Module AguaLHoistCloseRunSource.
Definition StepSound p depsName names levels lists graph nameTable lookup order target stack total declarations:=
 forall fuel index count sourceIndex targets entries before start values after table seen,
 Environment names levels lists graph nameTable lookup order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total count targets entries->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->count<>W 0->heap start=before->
 invoke p(exec p fuel)depsName[stackKey before stack count;index;sourceRow before order(stackKey before stack count);target;stack;sub count(W 1)]start=Ok(values,after)->
 Result names levels lists graph nameTable lookup order target stack total declarations sourceIndex targets entries before values(heap after).
Theorem trace p depsName names levels lists graph nameTable lookup order target stack total declarations:
 StepSound p depsName names levels lists graph nameTable lookup order target stack total declarations->
 forall index count before after,
 CloseRun p depsName index order target stack count before after->forall sourceIndex targets entries table seen,
 Environment names levels lists graph nameTable lookup order target total declarations before->
 Ready graph nameTable table seen before->NoteState before target stack total count targets entries->
 U index=Z.of_nat sourceIndex->(sourceIndex<List.length declarations)%nat->
 exists finalTargets finalTable finalSeen,
 SourceHoistPushWalk.Run lookup sourceIndex(Dependencies declarations)targets entries finalTargets/\
 Environment names levels lists graph nameTable lookup order target total declarations after/\
 Ready graph nameTable finalTable finalSeen after/\NoteState after target stack total(W 0)finalTargets[]/\
 HoistFrame before after/\Outside target stack total before after/\
 (forall address,address<>W 73->address<>W 74->readWord after(tier0 1)address=readWord before(tier0 1)address).
Proof.
 intros Sound index count before after Trace;induction Trace as[count m Zero|count m fuel start values middle final Nonzero Heap Call Tail IH];
 intros sourceIndex targets entries table seen Env Ready State Index Bound.
 - subst count;pose proof(AguaLHoistStackPop.empty m target stack total targets entries State)as Empty;subst entries.
   exists targets,table,seen;split;[constructor|split;[exact Env|split;[exact Ready|split;[exact State|split;[apply AguaLHoistFrame.refl|split;[apply AguaLHoistNoteOutside.refl|]]]]]].
   intros address First Second;reflexivity.
 - pose proof(Sound fuel index count sourceIndex targets entries m start values middle table seen Env Ready State Index Bound Nonzero Heap Call)as Step.
   destruct Step as[rest current references nextCount nextTable nextSeen Entries Values Members NextEnv NextReady NextState Frame Outside Controls].
   subst entries values;cbn[walkCount hd]in IH.
   destruct(IH sourceIndex
    (fst(SourceHoistNoteFold.notes lookup sourceIndex current references targets rest))
    (snd(SourceHoistNoteFold.notes lookup sourceIndex current references targets rest))nextTable nextSeen NextEnv NextReady NextState Index Bound)
   as[finalTargets[finalTable[finalSeen[Source[FinalEnv[FinalReady[FinalState[FinalFrame[FinalOutside FinalControls]]]]]]]]].
   exists finalTargets,finalTable,finalSeen;split.
   + eapply SourceHoistPushWalk.next with(rest:=rest)(current:=current)(references:=references);[exact Members|exact Source].
   + split;[exact FinalEnv|split;[exact FinalReady|split;[exact FinalState|split]]].
     * eapply AguaLHoistFrame.trans;[exact Frame|exact FinalFrame].
     * split;[eapply AguaLHoistNoteOutside.trans;[exact Outside|exact FinalOutside]|].
       intros address First Second;rewrite(FinalControls address First Second);exact(Controls address First Second).
Qed.
End AguaLHoistCloseRunSource.
Print Assumptions AguaLHoistCloseRunSource.trace.
