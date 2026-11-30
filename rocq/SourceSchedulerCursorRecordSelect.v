(** Both outcomes of a freshly claimed source block: consume its first
    record and use the real decrement reply, or advance the saturated
    local cursor without invoking a counter. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerCursorBranches
 SourceSchedulerNextReadyControl SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordConsume
 SourceSchedulerCursorRecordClaim SourceSchedulerCursorRecordSaturated SourceSchedulerQueueActorCursorFrames
 SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorReleaseEntry SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerRoutedState SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordSelect.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module N:=SourceSchedulerNextReadyControl.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module T:=SourceSchedulerCursorRecordTicks.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerCursorRecordClaim.
Module F:=SourceSchedulerQueueActorCursorFrames.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Definition phase key reply:=match reply with Some actual=>if (actual-1)=?0 then N.Returned(Some key)else N.Stop|None=>N.Request end.
Definition Chosen n key(reply:option nat):=match reply with Some _=>key<n|None=>key=n end.
Section Payload.
Context(V:Type).
Definition Receipt s out key reply:=match reply with
 |None=>CT.receipts V out=CT.receipts V s
 |Some actual=>exists index,CT.receipts V out=CT.receipts V s++[(key,(index,(actual-1)=?0))]end.
Theorem complete hash base gate ds jobs s who answer key:
 AM.Valid V hash base gate ds jobs s->RE.Ready V who s->Claim.Available V who s->
 AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(key,C.next(length ds)key)->key<=length ds->exists out reply,
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\ RE.Ready V who out /\ Claim.Available V who out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return answer) /\ AC.Free V who out /\
 W.blocks(CE.cursor V out)who=(S key,C.next(length ds)key) /\ Chosen(length ds)key reply /\ Receipt s out key reply /\
 SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\ CT.Physical V s out /\ SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V out)=SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V s).
Proof.
 intros Valid Available CursorReady At Free Block Bound;destruct(Nat.lt_ge_cases key(length ds))as[Inside|Outside].
 - destruct(SourceSchedulerCursorBranches.local who(CE.cursor V s)key(C.next(length ds)key)Block(C.advances _ _ Inside))
   as[local[Take[NewBlock[Reference[Used Others]]]]].
   destruct(SourceSchedulerCursorRecordConsume.complete V hash base gate ds jobs s who local key(proj1 Valid)(proj1(proj2 Valid))Available Take)
   as[out[actual[Run[After[Quiet[Ready[Cursor[Buffers[Locals[Physical [Receipts Records]]]]]]]]]]].
   change(CE.cursor V out=local)in Cursor.
   assert(Execution:AM.Runs V hash base gate ds jobs s out)by(apply AM.lift;exact Run).
   exists out,(Some actual);split;[exact Execution|split;[eapply AM.history;eassumption|split;[exact Ready|split]]].
   + unfold Claim.Available,T.reference in *;rewrite Cursor,Reference;exact CursorReady.
   + split;[eapply F.returned;eassumption|split;[eapply F.free;eassumption|split]].
     * rewrite Cursor;exact NewBlock.
     * split;[exact Inside|split;[exact Receipts|split;[exact Buffers|split;assumption]]].
 - assert(Equal:key=length ds)by lia;subst key;rewrite C.saturated in Block.
   destruct(SourceSchedulerCursorRecordSaturated.step V hash base gate ds jobs s who Block)as[out[One[NewBlock[Frame[Reference [Receipts Records]]]]]].
   assert(Execution:AM.Runs V hash base gate ds jobs s out).
   { apply AM.lift;econstructor;[exact One|constructor]. }
   exists out,None;split;[exact Execution|split;[eapply AM.history;eassumption|split;[eapply F.ready;eassumption|split]]].
   + unfold Claim.Available;rewrite Reference;exact CursorReady.
   + destruct Frame as[Counts[Buffers[Locals[Physical FrameReceipts]]]].
     split;[eapply F.returned;eassumption|split;[eapply F.free;eassumption|split]].
     * rewrite C.saturated;exact NewBlock.
     * split;[reflexivity|split;[exact Receipts|split;[exact Buffers|split;assumption]]].
Qed.
Theorem source n low high key reply:Chosen n key reply->
 N.advance n(N.mkState low high N.Claim)(N.Claimed key)=Some(N.selected n key(S key)(C.next n key)) /\
 match reply with
 |None=>N.selected n key(S key)(C.next n key)=N.mkState(S key)(C.next n key)(phase key reply)
 |Some actual=>N.advance n(N.selected n key(S key)(C.next n key))(N.Decremented((actual-1)=?0))=
   Some(N.mkState(S key)(C.next n key)(phase key reply))end.
Proof.
 intro ChosenCall;split;[reflexivity|destruct reply as[actual|];cbn[Chosen]in ChosenCall;unfold N.selected].
 - apply Nat.ltb_lt in ChosenCall;rewrite ChosenCall;reflexivity.
 - subst key;rewrite Nat.ltb_irrefl;reflexivity.
Qed.
End Payload.
End SourceSchedulerCursorRecordSelect.
Print Assumptions SourceSchedulerCursorRecordSelect.complete.
