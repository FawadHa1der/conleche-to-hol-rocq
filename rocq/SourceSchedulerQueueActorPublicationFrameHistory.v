(** Actual indexed record-call histories execute inside the shared
    scheduler, preserving the queue/counter/cursor state needed by the
    next worker call. Release frames follow the actual publication events. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueActorPublicationFrameStep SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorState SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState SourceInstallPublicationArray.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPublicationFrameHistory.
Section Payload.
Context(V:Type).
Theorem complete hash base gate ds jobs before events refs:SourceInstallPublicationArray.Runs V before events refs->forall s,
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->
 SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s)=before->exists out,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V out)=refs /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\
 SourceSchedulerQueueActorCursorTicks.Stable V s out /\
 (Forall(fun item=>SourceSchedulerQueueActorPublicationFrameStep.NoWrite V(snd item))events->SourceSchedulerQueueActorCounterTicks.Frames V s out).
Proof.
 intro Run;induction Run as[before|before[key event]mid events refs First Tail IH];intros s Valid Records.
 - exists s;split;[constructor|split;[exact Valid|split;[exact Records|split;[reflexivity|split;[apply SourceSchedulerQueueActorCursorTicks.stable_refl|intros;reflexivity]]]]].
 - assert(Step:SourceInstallPublicationArray.Step V(SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s))(key,event)mid)by(rewrite Records;exact First).
   destruct(SourceSchedulerQueueActorPublicationFrameStep.complete V hash base gate ds jobs s key event mid(proj1 Valid)Step)as[next[One[NextRecords[Cursor1[Frame1 NoWrite1]]]]].
   assert(Actual:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs s next)by(apply SourceSchedulerQueueActorAmbientExecution.primitive;exact One).
   pose proof(SourceSchedulerQueueActorAmbientExecution.one V hash base gate ds jobs s next Actual Valid)as NextValid.
   destruct(IH next NextValid NextRecords)as[out[Rest[After[OutRecords[Cursor2[Frame2 NoWrite2]]]]]].
   exists out;split;[eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Actual|exact Rest]|split;[exact After|split;[exact OutRecords|split]]].
   + rewrite Cursor2;exact Cursor1.
   + split;[eapply SourceSchedulerQueueActorCursorTicks.stable_trans;eassumption|].
     intro All;inversion All as[|item tail Head TailNoWrite];subst.
     unfold SourceSchedulerQueueActorCounterTicks.Frames in *;rewrite(NoWrite2 TailNoWrite);apply NoWrite1;exact Head.
Qed.
End Payload.
End SourceSchedulerQueueActorPublicationFrameHistory.
Print Assumptions SourceSchedulerQueueActorPublicationFrameHistory.complete.
