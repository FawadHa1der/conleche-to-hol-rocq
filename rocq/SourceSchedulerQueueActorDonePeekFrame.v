(** A completed-record peek cannot publish again, so its real shared
    execution preserves the active dependency-release frames as well as
    every previously available observer and all queue/counter fields. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorRecordReady
 SourceSchedulerQueueActorPeek SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorCursorTicks
 SourceSchedulerQueueActorCursorEntry SourceSchedulerQueueActorPublicationFrameStep SourceSchedulerQueueActorPublicationFrameHistory
 SourceSchedulerDonePackets SourceInstallDoneArray SourceInstallDoneRead SourceInstallDonePersistence
 SourceInstallPeekProgress SourceInstallPublicationArrayLift SourceInstallPublicationControl SourceInstallRecordState
 SourceTypedRefProtocol SourceTypedRefGetObservers SourceSchedulerGlobalState.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorDonePeekFrame.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs s who key packet:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready V who s->
 SourceSchedulerDonePackets.Holds V key packet s->exists out,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorRecordReady.Ready V who out /\
 SourceSchedulerQueueActorPeek.Result V who key s out(Some packet) /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\
 SourceSchedulerQueueActorCursorTicks.Stable V s out /\ SourceSchedulerQueueActorCounterTicks.Frames V s out /\
 SourceSchedulerDonePackets.Holds V key packet out /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready V observer s->SourceSchedulerQueueActorRecordReady.Ready V observer out).
Proof.
 intros Valid Ready(cell & At & CellValid & Spent & Good).
 change(nth_error(SourceSchedulerQueueActorPeek.records V s)key=Some cell)in At.
 destruct(SourceInstallPeekProgress.complete V cell who CellValid(Ready key cell At))as(events & after & value & Get & Call & AfterValid & Reply).
 destruct(SourceInstallDoneRead.actual V packet who cell events after value CellValid Spent Good Call Get)as[Value[AfterSpent AfterGood]].
 pose proof(proj2(proj2(proj2(SourceInstallDonePersistence.history V packet cell _ after Call CellValid Spent Good))))as All.
 destruct(SourceInstallPublicationArrayLift.complete V cell _ after Call(SourceSchedulerQueueActorPeek.records V s)key At)as(refs & Array & Selected & Others).
 destruct(SourceSchedulerQueueActorPublicationFrameHistory.complete V hash base gate ds jobs(SourceSchedulerQueueActorPeek.records V s)_ refs Array s Valid eq_refl)
 as(out & Run & After & Records & Cursor & Stable & NoWrites).
 assert(Frames:SourceSchedulerQueueActorCounterTicks.Frames V s out).
 { apply NoWrites;apply Forall_forall;intros item Member;apply in_map_iff in Member;destruct Member as[event[Equal Member]];subst item.
   rewrite Forall_forall in All;specialize(All event Member);destruct event;try exact I;contradiction. }
 assert(OutAt:nth_error(SourceSchedulerQueueActorPeek.records V out)key=Some after).
 { unfold SourceSchedulerQueueActorPeek.records;rewrite Records;exact Selected. }
 assert(Observers:forall observer,SourceSchedulerQueueActorRecordReady.Ready V observer s->SourceSchedulerQueueActorRecordReady.Ready V observer out).
 { intros observer ObserverReady index value0 Lookup.
   change(nth_error(SourceSchedulerQueueActorPeek.records V out)index=Some value0)in Lookup;unfold SourceSchedulerQueueActorPeek.records in Lookup;rewrite Records in Lookup.
   destruct(PeanoNat.Nat.eq_dec index key)as[Equal|Different].
   - subst index;rewrite Selected in Lookup;injection Lookup as Equal;subst value0.
     eapply SourceTypedRefGetObservers.complete;[exact Get|exact(ObserverReady key cell At)].
   - apply(ObserverReady index value0);rewrite Others in Lookup by exact Different;exact Lookup. }
 exists out;split;[exact Run|split;[exact After|split;[apply Observers;exact Ready|split]]].
 - unfold SourceSchedulerQueueActorPeek.Result;rewrite At;exists after,events,value.
   split;[exact Get|split;[exact Call|split;[rewrite Value;reflexivity|split;[exact OutAt|exact Reply]]]].
 - split;[exact Cursor|split;[exact Stable|split;[exact Frames|split;[|exact Observers]]]].
   exists after;split;[exact OutAt|split;[exact AfterValid|split;assumption]].
Qed.
End Payload.
End SourceSchedulerQueueActorDonePeekFrame.
Print Assumptions SourceSchedulerQueueActorDonePeekFrame.complete.
