(** The complete actual indexed tryTake runs in the shared scheduler.
    Missing records return false; present records use the acquired state,
    and a true reply carries the caller's actual publication permission. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationHistory
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerGlobalState
 SourceInstallTakeProgress SourceInstallPublicationArrayLift SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTake.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Definition Result who key s out answer:=match nth_error(records s)key with
 |None=>answer=false /\ out=s
 |Some before=>exists after prefix actual,
   SourceInstallPublicationControl.Runs V before(prefix++[SourceTypedRefProtocol.Modify who actual(fst(SourceInstallRecordState.take V actual))(snd(SourceInstallRecordState.take V actual))])after /\
   answer=fst(SourceInstallRecordState.take V actual) /\ nth_error(records out)key=Some after /\
   SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V after)who=SourceTypedRefProtocol.Returned(inr answer) /\
   (if answer then SourceInstallPublicationControl.ticket V after=SourceInstallPublicationControl.Held who else True)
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
   destruct(SourceInstallTakeProgress.complete V cell who CellValid(Ready key cell At))as[prefix[after[actual[Call[Bound[AfterValid[Reply Permission]]]]]]].
   destruct(SourceInstallPublicationArrayLift.complete V cell _ after Call(records s)key At)as[refs[Array[Selected Others]]].
   destruct(SourceSchedulerQueueActorPublicationHistory.complete V hash base gate ds jobs(records s)_ refs Array s Valid eq_refl)
   as[out[Run[After[Records[Cursor Frame]]]]].
   exists out,(fst(SourceInstallRecordState.take V actual));split;[exact Run|split;[exact After|split]].
   + unfold SourceSchedulerQueueActorRecordReady.Ready;rewrite Records.
     eapply SourceSchedulerQueueActorRecordReady.returned;[exact Ready|exact Selected|exact Reply|exact Others].
   + split;[exact Cursor|split;[exact Frame|]].
     unfold Result;rewrite At;exists after,prefix,actual.
     split;[exact Call|split;[reflexivity|split;[unfold records;rewrite Records;exact Selected|split;assumption]]].
 - exists s,false;split;[constructor|split;[exact Valid|split;[exact Ready|split;[reflexivity|split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|]]]]].
   unfold Result;rewrite At;split;reflexivity.
Qed.
End Payload.
End SourceSchedulerQueueActorTake.
Print Assumptions SourceSchedulerQueueActorTake.complete.
