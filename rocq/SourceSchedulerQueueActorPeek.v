(** The actual indexed peekDone over shared publication records. Missing
    entries return none; present entries use a new get and the exact
    retained record-state reply, while preserving caller resources. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationHistory
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerGlobalState
 SourceInstallPeekProgress SourceInstallPublicationArrayLift SourceInstallPublicationControl SourceInstallRecordState
 SourceTypedRefProtocol SourceTypedRefGetCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPeek.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Definition Result who key s out answer:=match nth_error(records s)key with
 |None=>answer=None /\ out=s
 |Some before=>exists after events actual,
   SourceTypedRefGetCall.Call(SourceInstallRecordState.RecordState V)bool who(SourceInstallPublicationControl.reference V before)events(SourceInstallPublicationControl.reference V after)actual /\
   SourceInstallPublicationControl.Runs V before(SourceTypedRefProtocol.Silent::map snd events)after /\
   answer=SourceInstallRecordState.peek V actual /\ nth_error(records out)key=Some after /\
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V after)who=SourceTypedRefProtocol.Returned(inl actual)
 end.
Theorem complete hash base gate ds jobs s who key:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready V who s->exists out answer,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\
 SourceSchedulerQueueActorCursorTicks.Stable V s out /\ Result who key s out answer.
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
     unfold Result;rewrite At;exists after,events,actual.
     split;[exact Get|split;[exact Call|split;[reflexivity|split;[unfold records;rewrite Records;exact Selected|exact Reply]]]].
 - exists s,None;split;[constructor|split;[exact Valid|split;[exact Ready|split;[reflexivity|split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|]]]]].
   unfold Result;rewrite At;split;reflexivity.
Qed.
End Payload.
End SourceSchedulerQueueActorPeek.
Print Assumptions SourceSchedulerQueueActorPeek.complete.
