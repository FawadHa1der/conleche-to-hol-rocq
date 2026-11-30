(** The actual indexed peekDone over shared publication records. Missing
    entries return none; present entries use a new get and the exact
    retained record-state reply, while preserving caller resources. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationHistory
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerGlobalState
 SourceInstallPeekProgress SourceInstallPublicationArrayLift SourceInstallPublicationControl SourceInstallRecordState
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefGetObservers SourceSchedulerQueueActorPeek.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPeekObservers.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Theorem complete hash base gate ds jobs s who key:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready V who s->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\
 SourceSchedulerQueueActorCursorTicks.Stable V s out /\ SourceSchedulerQueueActorPeek.Result V who key s out answer /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready V observer s->SourceSchedulerQueueActorRecordReady.Ready V observer out).
Proof.
 intros Valid Ready;destruct(nth_error(records s)key)as[cell|]eqn:At.
 - pose proof(SourceSchedulerQueueActorRecordReady.valid_at V hash base gate ds jobs s key cell(proj1 Valid)At)as CellValid.
   destruct(SourceInstallPeekProgress.complete V cell who CellValid(Ready key cell At))as(events & after & actual & Get & Call & AfterValid & Reply).
   destruct(SourceInstallPublicationArrayLift.complete V cell _ after Call(records s)key At)as(refs & Array & Selected & Others).
   destruct(SourceSchedulerQueueActorPublicationHistory.complete V hash base gate ds jobs(records s)_ refs Array s Valid eq_refl)
   as(out & Run & After & Records & Cursor & Frame).
   exists out,(SourceInstallRecordState.peek V actual);split;[exact Run|split;[exact After|split]].
   + unfold SourceSchedulerQueueActorRecordReady.Ready;rewrite Records.
     eapply SourceSchedulerQueueActorRecordReady.returned;[exact Ready|exact Selected|exact Reply|exact Others].
   + split;[exact Cursor|split;[exact Frame|]].
     split.
     * unfold SourceSchedulerQueueActorPeek.Result,SourceSchedulerQueueActorPeek.records;fold(records s);rewrite At;exists after,events,actual.
       split;[exact Get|split;[exact Call|split;[reflexivity|split;[unfold records;rewrite Records;exact Selected|exact Reply]]]].
     * intros observer ObserverReady index value Lookup.
       change(nth_error(records out)index=Some value)in Lookup;unfold records in Lookup;rewrite Records in Lookup.
       destruct(Nat.eq_dec index key)as[Equal|Different].
       -- subst index;rewrite Selected in Lookup;injection Lookup as Equal;subst value.
          eapply SourceTypedRefGetObservers.complete;[exact Get|exact(ObserverReady key cell At)].
       -- apply(ObserverReady index value);rewrite Others in Lookup by exact Different;exact Lookup.
 - exists s,None;split;[constructor|split;[exact Valid|split;[exact Ready|split;[reflexivity|split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|]]]]].
   split;[unfold SourceSchedulerQueueActorPeek.Result,SourceSchedulerQueueActorPeek.records;fold(records s);rewrite At;split;reflexivity|intros observer ReadyObserver;exact ReadyObserver].
Qed.
End Payload.
End SourceSchedulerQueueActorPeekObservers.
Print Assumptions SourceSchedulerQueueActorPeekObservers.complete.
