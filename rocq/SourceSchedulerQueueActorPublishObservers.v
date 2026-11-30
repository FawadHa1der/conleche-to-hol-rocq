(** Actual indexed publication preserves all previously available observers.
    Complete actual indexed set(done q), authorized by the caller's
    successful claim ticket. Its final exchange activates the concrete
    dependency-release frame, retaining all cursor/counter eligibility. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceInstallPublishObservers SourceInstallPublicationSplit SourceInstallPublicationArrayLift
 SourceInstallPublicationArray SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol ExportRoundsSet
 SourceSchedulerQueueActorRecordReady SourceSchedulerQueueActorPublicationHistory SourceSchedulerQueueActorPublishedCursor
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorCursorTicks SourceSchedulerQueueActorCursorEntry SourceSchedulerGlobalState SourceDependencyGraph
 SourceReleaseFrameLifecycle SourceSchedulerReleaseTraversal.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPublishObservers.
Section Payload.
Context(V:Type).
Definition records s:=SourceSchedulerGlobalState.records V(SourceSchedulerQueueActorCounterTicks.scheduler V s).
Theorem complete hash base gate ds jobs s who key cell value:
 SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorRecordReady.Ready V who s->
 nth_error(records s)key=Some cell->SourceInstallPublicationControl.ticket V cell=SourceInstallPublicationControl.Held who->
 exists out deps after old,
 SourceSchedulerQueueActorAmbientExecution.Runs V hash base gate ds jobs s out /\ SourceSchedulerQueueActorAmbientExecution.Valid V hash base gate ds jobs out /\
 SourceSchedulerQueueActorRecordReady.Ready V who out /\ nth_error(records out)key=Some after /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference V after)=Some(SourceInstallRecordState.Done V value) /\
 SourceTypedRefProtocol.threads(SourceInstallPublicationControl.reference V after)who=SourceTypedRefProtocol.Returned(inl old) /\
 SourceInstallPublicationControl.ticket V after=SourceInstallPublicationControl.Spent /\
 (exists prefix,SourceInstallPublicationControl.Runs V cell(prefix++[SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value)])after) /\
 nth_error(SourceDependencyGraph.run hash base gate ds jobs)key=Some deps /\
 nth_error(SourceSchedulerGlobalState.frames V(SourceSchedulerQueueActorCounterTicks.scheduler V out))key=Some(SourceReleaseFrameLifecycle.mkSlot(SourceSchedulerReleaseTraversal.initial deps)true) /\
 SourceSchedulerQueueActorCursorEntry.cursor V out=SourceSchedulerQueueActorCursorEntry.cursor V s /\ SourceSchedulerQueueActorCursorTicks.Stable V s out /\
 (forall observer,SourceSchedulerQueueActorRecordReady.Ready V observer s->SourceSchedulerQueueActorRecordReady.Ready V observer out).
Proof.
 intros Valid Ready At Ticket.
 pose proof(SourceSchedulerQueueActorRecordReady.valid_at V hash base gate ds jobs s key cell(proj1 Valid)At)as CellValid.
 destruct(SourceInstallPublishObservers.complete V cell who value CellValid(Ready key cell At)Ticket)
 as(prefix & after & old & Call & Bound & CellAfterValid & Cell & Reply & Spent & Observers).
 destruct(SourceInstallPublicationSplit.last V cell prefix _ after Call)as(last & Prefix & Last).
 destruct(SourceInstallPublicationArrayLift.complete V cell prefix last Prefix(records s)key At)as(refsPrefix & ArrayPrefix & Selected & Others).
 destruct(SourceSchedulerQueueActorPublicationHistory.complete V hash base gate ds jobs(records s)_ refsPrefix ArrayPrefix s Valid eq_refl)
 as(mid & Enter & MidValid & MidRecords & Cursor1 & Frame1).
 assert(MidAt:nth_error(records mid)key=Some last)by(unfold records;rewrite MidRecords;exact Selected).
 set(refs:=ExportRoundsSet.set(SourceInstallPublicationControl.State V)(records mid)key after).
 assert(Final:SourceInstallPublicationArray.Step V(records mid)(key,SourceTypedRefProtocol.Swapped who old(SourceInstallRecordState.Done V value))refs).
 { eapply SourceInstallPublicationArray.indexed;[exact MidAt|exact Last]. }
 destruct(SourceSchedulerQueueActorPublishedCursor.published V hash base gate ds jobs mid key who old value refs(proj1 MidValid)Final)
 as(out & deps & One & Row & Slot & OutRecords & Counts & Buffers & Locals & Physical & Receipts & Cursor2).
 assert(Actual:SourceSchedulerQueueActorAmbientExecution.Step V hash base gate ds jobs mid out)by(apply SourceSchedulerQueueActorAmbientExecution.primitive;exact One).
 assert(OutAt:nth_error(records out)key=Some after)by(unfold records;rewrite OutRecords;eapply SourceInstallPublicationArray.same;exact MidAt).
 assert(OutOthers:forall other,other<>key->nth_error(records out)other=nth_error(records s)other).
 { intros other Different;unfold records at 1;rewrite OutRecords;unfold refs;rewrite SourceInstallPublicationArray.other by exact Different.
   unfold records at 1;rewrite MidRecords;apply Others;exact Different. }
 assert(Frame2:SourceSchedulerQueueActorCursorTicks.Stable V mid out).
 { split;[exact Counts|split;[exact Buffers|split;[exact Locals|split;[exact Physical|exact Receipts]]]]. }
 exists out,deps,after,old;split.
 - eapply SourceSchedulerQueueActorAmbientExecution.append;[exact Enter|eapply SourceSchedulerQueueActorAmbientExecution.more;[exact Actual|constructor]].
 - split;[eapply SourceSchedulerQueueActorAmbientExecution.one;[exact Actual|exact MidValid]|split].
   + eapply SourceSchedulerQueueActorRecordReady.returned;[exact Ready|exact OutAt|exact Reply|exact OutOthers].
   + split;[exact OutAt|split;[exact Cell|split;[exact Reply|split;[exact Spent|split;[exists prefix;exact Call|split;[exact Row|split;[exact Slot|split]]]]]]].
     * rewrite Cursor2;exact Cursor1.
     * split;[eapply SourceSchedulerQueueActorCursorTicks.stable_trans;eassumption|].
       intros observer ObserverReady index value0 Lookup;destruct(Nat.eq_dec index key)as[Equal|Different].
       -- subst index;change(nth_error(records out)key=Some value0)in Lookup;rewrite OutAt in Lookup;injection Lookup as Equal;subst value0.
          apply Observers;exact(ObserverReady key cell At).
       -- apply(ObserverReady index value0);change(nth_error(records out)index=Some value0)in Lookup;
          rewrite OutOthers in Lookup by exact Different;exact Lookup.
Qed.
End Payload.
End SourceSchedulerQueueActorPublishObservers.
Print Assumptions SourceSchedulerQueueActorPublishObservers.complete.
