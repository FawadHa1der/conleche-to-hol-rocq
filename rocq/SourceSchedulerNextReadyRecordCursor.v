(** The complete cursor part of nextReady chooses its branch from actual
    local bounds, executes the real cursor/counter operations, and retains
    the exact literal control trace. The physical mutex is unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerLocalCursor SourceSchedulerCursorCalls SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace
 SourceSchedulerQueueActorCursorEntry SourceSchedulerCursorRecordClaim SourceSchedulerCursorRecordSelect
 SourceSchedulerCursorRecordLocal SourceSchedulerCursorRecordFresh SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorMutexProtocol SourceSchedulerMutex SourceDeferredCallerProgram
 SourceSchedulerRoutedState SourceSchedulerReadyRecords SourceSchedulerReadyPrefix.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyRecordCursor.
Module W:=SourceSchedulerLocalCursor.
Module C:=SourceSchedulerCursorCalls.
Module N:=SourceSchedulerNextReadyControl.
Module T:=SourceSchedulerNextReadyTrace.
Module CE:=SourceSchedulerQueueActorCursorEntry.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module RE:=SourceSchedulerQueueActorReleaseEntry.
Module Claim:=SourceSchedulerCursorRecordClaim.
Module Select:=SourceSchedulerCursorRecordSelect.
Module AS:=SourceSchedulerQueueActorState.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module AC:=SourceSchedulerQueueActorAmbientCalls.
Module MP:=SourceSchedulerQueueActorMutexProtocol.
Module M:=SourceSchedulerMutex.
Definition Outcome n state:=match N.phase state with
 |N.Stop|N.Request=>True|N.Returned(Some key)=>key<n|_=>False end.
Definition ReadyOutcome state receipts:=match N.phase state with
 |N.Returned(Some key)=>In key(SourceSchedulerReadyRecords.ready receipts)|_=>True end.
Lemma receipt_member receipts prefix key index:receipts=prefix++[(key,(index,true))]->In key(SourceSchedulerReadyRecords.ready receipts).
Proof.
 intro Equal;rewrite Equal,SourceSchedulerReadyPrefix.ready_append;apply in_or_app;right;cbn[SourceSchedulerReadyRecords.ready In];auto.
Qed.
Section Payload.
Context(V:Type).
Theorem unowned s out:CT.Physical V s out->M.owner(MP.mutex V(AS.shared V s))=None->M.owner(MP.mutex V(AS.shared V out))=None.
Proof. intros[Raw Tx]Free;unfold MP.mutex in *;rewrite Raw;exact Free. Qed.
Theorem complete hash base gate ds jobs s who answer low high:
 AM.Valid V hash base gate ds jobs s->RE.Ready V who s->Claim.Available V who s->
 AS.actors V s who=AS.Ready(SourceDeferredCallerProgram.Return answer)->AC.Free V who s->
 W.blocks(CE.cursor V s)who=(low,high)->M.owner(MP.mutex V(AS.shared V s))=None->exists out events choice,
 AM.Runs V hash base gate ds jobs s out /\ AM.Valid V hash base gate ds jobs out /\ RE.Ready V who out /\ Claim.Available V who out /\
 AS.actors V out who=AS.Ready(SourceDeferredCallerProgram.Return answer) /\ AC.Free V who out /\ M.owner(MP.mutex V(AS.shared V out))=None /\
 W.blocks(CE.cursor V out)who=(N.lo choice,N.hi choice) /\
 T.Runs(length ds)(N.mkState low high N.Cursor)events choice /\ Outcome(length ds)choice /\ CT.Physical V s out /\
 SourceSchedulerRoutedState.buffers V(CT.routing V out)=SourceSchedulerRoutedState.buffers V(CT.routing V s) /\ ReadyOutcome choice(CT.receipts V out) /\ SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V out)=SourceSchedulerGlobalState.SourceSchedulerGlobalState.records V(CT.scheduler V s).
Proof.
 intros Valid Ready Available At Free Block Unowned;destruct(Nat.lt_ge_cases low high)as[Inside|Empty].
 - destruct(SourceSchedulerCursorRecordLocal.complete V hash base gate ds jobs s who answer low high Valid Ready Available At Free Block Inside)
   as[out[actual[Run[After[OutReady[OutAt[OutFree[OutBlock[First[Second[Buffers[Receipts[OutAvailable [Physical Records]]]]]]]]]]]]]].
   exists out,[N.SelectLocal;N.Decremented((actual-1)=?0)],(N.mkState(S low)high(if (actual-1)=?0 then N.Returned(Some low)else N.Stop)).
   split;[exact Run|split;[exact After|split;[exact OutReady|split;[exact OutAvailable|split;[exact OutAt|split;[exact OutFree|split]]]]]].
   + eapply unowned;eassumption.
   + split;[exact OutBlock|split;[eapply T.two;eassumption|split]].
     * pose proof(N.bound(length ds)_ _ _ First)as Bound;destruct((actual-1)=?0);[exact Bound|exact I].
     * split;[exact Physical|split;[exact Buffers|split;[|exact Records]]].
       cbn[ReadyOutcome N.phase];destruct((actual-1)=?0)eqn:Zero;[|exact I].
       destruct Receipts as[index Receipt];eapply receipt_member;exact Receipt.
 - destruct(SourceSchedulerCursorRecordFresh.complete V hash base gate ds jobs s who answer low high Valid Ready Available At Free Block Empty)
   as[out[key[reply[Run[After[OutReady[OutAvailable[OutAt[OutFree[OutBlock[First[Chosen[Receipt[Buffers [Physical Records]]]]]]]]]]]]]]].
   destruct(Select.source(length ds)low high key reply Chosen)as[Claimed Last].
   exists out,(N.StartClaim::N.Claimed key::match reply with Some actual=>[N.Decremented((actual-1)=?0)]|None=>[]end),
     (N.mkState(S key)(C.next(length ds)key)(Select.phase key reply)).
   split;[exact Run|split;[exact After|split;[exact OutReady|split;[exact OutAvailable|split;[exact OutAt|split;[exact OutFree|split]]]]]].
   + eapply unowned;eassumption.
   + split;[exact OutBlock|split].
     * eapply T.more;[exact First|destruct reply as[actual|]].
       -- eapply T.two;[exact Claimed|exact Last].
       -- rewrite Last in Claimed;apply T.one;exact Claimed.
     * split;[destruct reply as[actual|];cbn[Outcome N.phase Select.phase];[destruct((actual-1)=?0);[exact Chosen|exact I]|exact I]|].
       split;[exact Physical|split;[exact Buffers|split;[|exact Records]]].
       destruct reply as[actual|];cbn[ReadyOutcome N.phase Select.phase];[destruct((actual-1)=?0)eqn:Zero;[|exact I]|exact I].
       destruct Receipt as[index Equal];try rewrite Zero in Equal;eapply receipt_member;exact Equal.
Qed.
End Payload.
End SourceSchedulerNextReadyRecordCursor.
Print Assumptions SourceSchedulerNextReadyRecordCursor.complete.
