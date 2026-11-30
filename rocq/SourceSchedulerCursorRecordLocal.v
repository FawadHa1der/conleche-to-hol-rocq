(** Complete nextReady's existing-local-block branch in the ambient shared
    queue execution. Both source decisions follow from actual local state
    and the executed indexed decrement; private queue programs are framed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerLocalCursor SourceSchedulerCursorBranches
 SourceSchedulerNextReadyControl SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordConsume
 SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerRawDeferredState SourceSchedulerRoutedState
 SourceDeferredCallerProgram.
Import ListNotations.
From ConLeche Require Import SourceSchedulerCursorRecordClaim SourceSchedulerCursorRecordTicks.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordLocal.
Module W:=SourceSchedulerLocalCursor.
Module N:=SourceSchedulerNextReadyControl.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer low high:
 AM.Valid V hash base gate ds jobs s->RE.Ready V who s->SourceSchedulerCursorRecordClaim.Available V who s->
 AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->low<high->exists out actual,
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\ RE.Ready V who out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return answer) /\ AC.Free V who out /\
 W.blocks(CE.cursor V out)who=(S low,high) /\
 N.advance(length ds)(N.mkState low high N.Cursor)N.SelectLocal=Some(N.mkState(S low)high(N.Count low)) /\
 N.advance(length ds)(N.mkState(S low)high(N.Count low))(N.Decremented((actual-1)=?0))=
   Some(N.mkState(S low)high(if (actual-1)=?0 then N.Returned(Some low)else N.Stop)) /\
 SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\
 (exists index,CT.receipts V out=CT.receipts V s++[(low,(index,(actual-1)=?0))]) /\ SourceSchedulerCursorRecordClaim.Available V who out /\ CT.Physical V s out /\ SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V out)=SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V s).
Proof.
 intros Valid Available CursorReady At Free Block Inside.
 destruct(SourceSchedulerCursorBranches.local who(CE.cursor V s)low high Block Inside)as[local[Take[NewBlock[Reference[Used Others]]]]].
 destruct(CE.global V hash base gate ds jobs s(proj1 Valid))as[Publications[Cursor Rest]].
 pose proof(proj1(proj2(W.taken(length ds)(CE.cursor V s)who local low Cursor Take)))as Bound.
 destruct(SourceSchedulerCursorRecordConsume.complete V hash base gate ds jobs s who local low(proj1 Valid)(proj1(proj2 Valid))Available Take)
 as[out[actual[Run[After[Quiet[Ready[FinalCursor[Buffers[Locals[Physical [Receipts Records]]]]]]]]]]].
 change(CE.cursor V out=local)in FinalCursor.
 assert(Execution:AM.Runs V hash base gate ds jobs s out)by(apply AM.lift;exact Run).
 exists out,actual;split;[exact Execution|split;[eapply AM.history;[exact Execution|exact Valid]|split;[exact Ready|split]]].
 - rewrite Locals;exact At.
 - split.
   + unfold AC.Free,SourceSchedulerQueueActorMutexProtocol.phase,SourceSchedulerQueueActorMutexProtocol.mutex in *.
     rewrite(proj1 Physical);exact Free.
   + split;[rewrite FinalCursor;exact NewBlock|split].
     * rewrite(N.local(length ds)low high Inside);unfold N.selected;apply Nat.ltb_lt in Bound;rewrite Bound;reflexivity.
     * split;[reflexivity|split;[exact Buffers|split;[exact Receipts|split]]].
       -- unfold SourceSchedulerCursorRecordClaim.Available,SourceSchedulerCursorRecordTicks.reference in *;rewrite FinalCursor,Reference;exact CursorReady.
       -- split;assumption.
Qed.
End Payload.
End SourceSchedulerCursorRecordLocal.
Print Assumptions SourceSchedulerCursorRecordLocal.complete.
