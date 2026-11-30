(** Complete nextReady's fresh-claim branch from an exhausted local block.
    Claim invocation, overlapping cursor ticks, local increment and the
    optional indexed decrement all execute on the actual shared state. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerNextReadyControl
 SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordClaim SourceSchedulerCursorRecordSelect
 SourceSchedulerQueueActorCursorFrames SourceSchedulerCursorRecordTicks SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerRoutedState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerCursorRecordFresh.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module N:=SourceSchedulerNextReadyControl.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module Claim:=SourceSchedulerCursorRecordClaim.
Module Select:=SourceSchedulerCursorRecordSelect.
Module F:=SourceSchedulerQueueActorCursorFrames.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who answer low high:
 AM.Valid V hash base gate ds jobs s->RE.Ready V who s->Claim.Available V who s->
 AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->high<=low->exists out key reply,
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\ RE.Ready V who out /\ Claim.Available V who out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return answer) /\ AC.Free V who out /\
 W.blocks(CE.cursor V out)who=(S key,C.next(length ds)key) /\
 N.advance(length ds)(N.mkState low high N.Cursor)N.StartClaim=Some(N.mkState low high N.Claim) /\
 Select.Chosen(length ds)key reply /\ Select.Receipt V s out key reply /\
 SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\ CT.Physical V s out /\ SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V out)=SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V s).
Proof.
 intros Valid Ready Available At Free Block Empty.
 destruct(Claim.complete V hash base gate ds jobs s who(proj1 Valid)(proj1(proj2 Valid))Available)
 as[mid[key[Prefix[MidValid[MidQuiet[MidAvailable[Reply[MidBlock[Bound [Frame Records1]]]]]]]]]].
 assert(First:AM.Runs V hash base gate ds jobs s mid)by(apply AM.lift;exact Prefix).
 pose proof(AM.history V hash base gate ds jobs s mid First Valid)as Mid.
 pose proof(F.ready V who s mid Frame Ready)as MidReady.
 destruct Frame as[Counts1[Buffers1[Locals1[Physical1 Receipts1]]]].
 destruct(Select.complete V hash base gate ds jobs mid who answer key Mid MidReady MidAvailable
   (F.returned V who answer s mid Locals1 At)(F.free V who s mid Physical1 Free)MidBlock Bound)
 as[out[reply[Tail[After[OutReady[OutAvailable[OutAt[OutFree[OutBlock[Chosen[Receipts2[Buffers2 [Physical2 Records2]]]]]]]]]]]]].
 exists out,key,reply;split;[eapply AM.append;eassumption|split;[exact After|split;[exact OutReady|split;[exact OutAvailable|split;[exact OutAt|split;[exact OutFree|split;[exact OutBlock|split]]]]]]].
 - cbn[N.advance N.phase N.lo N.hi N.next];apply Nat.ltb_ge in Empty;rewrite Empty;reflexivity.
 - split;[exact Chosen|split].
   + destruct reply as[actual|];cbn[Select.Receipt]in *.
     * destruct Receipts2 as[index Receipt];exists index;rewrite Receipt,Receipts1;reflexivity.
     * rewrite Receipts2;exact Receipts1.
   + split;[rewrite Buffers2;exact Buffers1|split].
     * destruct Physical1 as[Raw1 Tx1];destruct Physical2 as[Raw2 Tx2];split;[rewrite Raw2;exact Raw1|rewrite Tx2;exact Tx1].
     * rewrite Records2;exact Records1.
Qed.
End Payload.
End SourceSchedulerCursorRecordFresh.
Print Assumptions SourceSchedulerCursorRecordFresh.complete.
