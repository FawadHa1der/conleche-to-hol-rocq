(** Main can peek and take the next Free record without changing
    any other record. The selected ticks affect the same physical
    array as the claim and return instructions. A general pending-call
    history need not have this property, as it can include unrelated
    worker invocations. The result stops at SelfInstall entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceDependencyGraph
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopFirstGet
 SourceParallelWorkerStopCleanup SourceParallelRefinedNotificationTransport
 SourceParallelWorkerClaimMachine SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelRuntimeControlledAcquire
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign
 SourcePromiseAcquirePrelude SourcePromiseClaimAcquired SourcePromiseFineSchedulerExecution
 SourcePromiseFinePhase SourcePromiseRecordCall SourcePromiseRecordCommand
 SourcePromiseRecordProgress SourcePromisePublishFootprint SourcePromiseFineRecordAction
 SourcePromiseInstallerResources SourcePromiseLookupAvailable
 SourceInstallCallerControl SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallRecordState SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPacketOrigin ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopNextClaim.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation RecordValue := (SourceInstallRecordState.RecordState Body.Packet).
Local Notation ref := (SourceInstallPublicationControl.reference Body.Packet).
Local Notation free := (SourceInstallRecordState.Free Body.Packet).
Local Notation peek := SourcePromiseRecordCall.Peek.
Local Notation take := SourcePromiseRecordCall.Take.
Local Notation silent := SourcePromiseRecordCommand.silent.
Local Notation reply := SourceParallelWorkerStopFirstGet.reply.
Local Notation phase := SourceParallelWorkerStopAcquired.phase.
Local Notation Ready := (SourcePromiseInstallerResources.Ready 0).
Local Notation idle := SourcePromiseFinePhase.Idle.
Local Notation caller := (C.caller W.Value).
Local Notation promises := (fun s => Body.promises (Fine.body (PS.shared s))).

Definition records s := Fine.records (PS.shared s).
Definition OtherRecords key before after :=
 forall index, index<>key ->
 nth_error (records after) index=nth_error (records before) index.
Definition Untouched (ds:list Declaration) key s :=
 forall index, key<=index -> index<length ds ->
 nth_error (records s) index=Some (SourceInstallPublicationControl.initial Body.Packet).

Lemma other_append key a b c :
 OtherRecords key a b -> OtherRecords key b c -> OtherRecords key a c.
Proof. intros First Last i Ne. exact (eq_trans (Last i Ne) (First i Ne)). Qed.

Lemma changed key before after next :
 records after=ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
   (records before) key next -> OtherRecords key before after.
Proof.
 intros Stored i Ne. rewrite Stored. apply SourceInstallPublicationArray.other. exact Ne.
Qed.

Lemma later ds key before after :
 Untouched ds key before -> OtherRecords key before after ->
 Untouched ds (Datatypes.S key) after.
Proof.
 intros Fresh Frame i Higher Bound. rewrite Frame by lia. apply Fresh;lia.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs key:nat).
Local Notation first := (PS.initial ds hash base gate jobs).
Local Notation prefix := (PS.Runs mode fuel pins ds hash parts base gate jobs first).
Local Notation valid := (SourcePromiseCallerPhysical.Valid ds hash base gate jobs).
Local Notation call := (SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base
 gate jobs 0 key).
Local Notation step := (SourcePromiseRecordCall.Step mode fuel pins ds hash parts base
 gate jobs 0 key).
Local Notation position := SourcePromiseRecordCall.state.
Local Notation begin := SourcePromiseRecordCall.Begin.
Local Notation waiting := SourcePromiseRecordCall.Waiting.
Local Notation done := SourcePromiseRecordCall.Done.

Definition Prepared index s :=
 prefix s /\ PS.pending s 0=None /\ phase s=idle /\ Ready s /\
 SourcePromiseLookupAvailable.Before index (promises s) /\ Untouched ds index s.

Theorem initialized : Prepared 0 first.
Proof.
 split; [constructor|split; [reflexivity|split; [reflexivity|split]]].
 - apply SourcePromiseInstallerResources.initialized.
 - split; [intros i Impossible;lia|].
   intros i Lower Bound.
   change (nth_error (SourceInstallPublicationArray.initial Body.Packet
     (length (SourceDependencyGraph.run hash base gate ds jobs))) i=
     Some (SourceInstallPublicationControl.initial Body.Packet)).
   rewrite SourceDependencyGraph.size. apply SourceInstallPublicationArray.initial_at.
   exact Bound.
Qed.

(** A physical tick by the actor servicing this one cell. The array
    equation is kept here so the same construction can be used by
    publication ticks in addition to the peek and take calls. *)
Lemma one s cell actor raw event :
 valid s -> nth_error (records s) key=Some cell ->
 P.tick actor (ref cell)=Some (raw,event) ->
 exists out after,
 SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs 0 s out /\
 nth_error (records out) key=Some after /\ ref after=raw /\
 PS.pending out=PS.pending s /\ SourcePromisePublishFootprint.Frame s out /\
 OtherRecords key s out.
Proof.
 intros Valid At Tick.
 set (after:=SourceInstallPublicationControl.observed Body.Packet cell raw event).
 assert (Observed : SourceInstallPublicationControl.advance Body.Packet actor cell=
   Some (after,event)).
 { unfold SourceInstallPublicationControl.advance. rewrite Tick. reflexivity. }
 assert (Physical : SourceInstallPublicationArray.Step Body.Packet (records s) (key,event)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
     (records s) key after)).
 { eapply SourceInstallPublicationArray.indexed; [exact At|].
   eapply SourceInstallPublicationControl.tick. exact Observed. }
 destruct (SourceSchedulerQueueActorPublicationStep.complete Body.Packet hash base gate
   ds jobs (SourcePromiseCallerPhysical.scheduler s) key event _ (proj1 Valid) Physical)
   as (scheduler & Selected & Changed & Cursor & Stable).
 set (out:=PS.recorded s (SourcePromiseFineRecordAction.Tick actor) scheduler (PS.pending s)).
 exists out,after. split.
 - eapply SourcePromiseCallerForeign.tick; [exact At|exact Observed| |exact Changed].
   apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Selected.
 - split.
   + change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet
       scheduler) key=Some after).
     unfold SourceSchedulerQueueActorPacketOrigin.records. rewrite Changed.
     eapply SourceInstallPublicationArray.same. exact At.
   + split; [|split; [reflexivity|split]].
     * unfold after, SourceInstallPublicationControl.observed.
       destruct event as [|w v|w old answer new|w old new]; try reflexivity.
       destruct answer; reflexivity.
     * apply SourcePromisePublishFootprint.recorded. exact Stable.
     * apply changed with (next:=after). exact Changed.
Qed.

Lemma ticks command raw events last :
 SourceTypedRefTickRuns.Runs RecordValue bool raw events last -> forall s cell,
 valid s -> nth_error (records s) key=Some cell -> ref cell=raw ->
 PS.pending s 0=Some key ->
 exists out after, call (position s (waiting command)) (position out (waiting command)) /\
 nth_error (records out) key=Some after /\ ref after=last /\
 PS.pending out=PS.pending s /\ SourcePromisePublishFootprint.Frame s out /\
 OtherRecords key s out.
Proof.
 intro Run. induction Run as [raw|raw actor event mid events last Tick Tail IH];
   intros s cell Valid At Reference Pending.
 - exists s,cell. split; [constructor|split; [exact At|split; [exact Reference|]]].
   split; [reflexivity|split; [apply SourcePromisePublishFootprint.same|]].
   intros i Ne. reflexivity.
 - rewrite <-Reference in Tick.
   destruct (one s cell actor mid event Valid At Tick)
     as (next & value & First & Found & Ref & Same & Frame & Others).
   assert (Physical : valid next).
   { eapply SourcePromiseCallerPhysical.step;
       [eapply SourcePromiseCallerForeign.actual;exact First|exact Valid]. }
   assert (Busy : PS.pending next 0=Some key) by (rewrite Same;exact Pending).
   destruct (IH next value Physical Found Ref Busy)
     as (out & after & Rest & Final & Value & Unchanged & Stable & Kept).
   exists out,after. split.
   + eapply SourcePromiseRecordCall.more; [|exact Rest].
     eapply SourcePromiseRecordCall.interleave.
     * eapply SourcePromiseCallerForeign.actual. exact First.
     * exact Pending.
     * exact Busy.
     * eapply SourcePromiseCallerForeign.shared. exact First.
   + split; [exact Final|split; [exact Value|split; [exact (eq_trans Unchanged Same)|]]].
     split.
     * eapply SourcePromisePublishFootprint.append; [exact Frame|exact Stable].
     * eapply other_append; [exact Others|exact Kept].
Qed.

Lemma invoke before cell command :
 prefix before -> PS.pending before 0=None ->
 nth_error (records before) key=Some cell -> P.cell (ref cell)=Some free ->
 exists mid next,
 step (position before (begin command)) (position mid (waiting command)) /\
 prefix mid /\ nth_error (records mid) key=Some next /\ PS.pending mid 0=Some key /\
 P.cell (ref next)=Some free /\
 P.threads (ref next) 0=SourceTypedRefHistory.waiting RecordValue bool
   (SourcePromiseRecordCommand.operation command) /\
 SourcePromisePublishFootprint.Frame before mid /\ OtherRecords key before mid.
Proof.
 intros Prefix Pending At Full.
 pose proof (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base
   gate jobs before Prefix) as Valid.
 pose proof (PS.available mode fuel pins ds hash parts base gate jobs before 0 Prefix
   Pending key cell At) as Available.
 set (op:=SourcePromiseRecordCommand.operation command).
 set (raw:=P.update (ref cell) 0 (SourceTypedRefHistory.waiting RecordValue bool op)).
 assert (Issue : SourceTypedRefHistory.invoke RecordValue bool 0 op (ref cell)=Some raw).
 { unfold SourceTypedRefHistory.invoke. destruct Available as [Idle|[value Returned]].
   - rewrite Idle. reflexivity.
   - rewrite Returned. reflexivity. }
 set (next:=SourceInstallPublicationControl.kept Body.Packet cell raw).
 assert (Physical : SourceInstallPublicationArray.Step Body.Packet (records before) (key,silent)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
     (records before) key next)).
 { eapply SourceInstallPublicationArray.indexed; [exact At|].
   apply SourcePromiseRecordCommand.physical with (command:=command) (owner:=0).
   exact Issue. }
 destruct (SourceSchedulerQueueActorPublicationStep.complete Body.Packet hash base gate
   ds jobs (SourcePromiseCallerPhysical.scheduler before) key silent _ (proj1 Valid) Physical)
   as (scheduler & Selected & Changed & Cursor & Stable).
 set (mid:=PS.recorded before (SourcePromiseRecordCall.action command 0) scheduler
   (SourceInstallCallerControl.replace (PS.pending before) 0 (Some key))).
 assert (Run : step (position before (begin command)) (position mid (waiting command))).
 { eapply SourcePromiseRecordCall.invoke with (cell:=cell) (next:=next) (event:=silent).
   - exact Pending.
   - exact At.
   - apply SourcePromiseRecordCommand.invoked. exact Issue.
   - apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Selected.
   - exact Changed. }
 exists mid,next. split; [exact Run|split].
 - eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   eapply (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs 0 key
     (position before (begin command)) (position mid (waiting command))).
   eapply SourcePromiseRecordCall.more; [exact Run|constructor].
 - split.
   + change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet
       scheduler) key=Some next).
     unfold SourceSchedulerQueueActorPacketOrigin.records. rewrite Changed.
     eapply SourceInstallPublicationArray.same. exact At.
   + split; [apply SourceInstallCallerControl.same|split; [exact Full|split]].
     * reflexivity.
     * split; [apply SourcePromisePublishFootprint.recorded;exact Stable|].
       apply changed with (next:=next). exact Changed.
Qed.

Lemma answered before cell command :
 prefix before -> PS.pending before 0=None ->
 nth_error (records before) key=Some cell -> P.cell (ref cell)=Some free ->
 exists after last,
 call (position before (begin command)) (position after (done (reply command))) /\
 prefix after /\ PS.pending after 0=None /\
 nth_error (records after) key=Some last /\
 (command=peek -> P.cell (ref last)=Some free) /\
 SourcePromisePublishFootprint.Frame before after /\ OtherRecords key before after.
Proof.
 intros Prefix Pending At Full.
 destruct (invoke before cell command Prefix Pending At Full)
   as (mid & next & First & Mid & Next & Busy & Cell & Waiting & Frame & Others).
 destruct (SourceParallelWorkerStopFirstGet.occupied command (ref next) Cell Waiting)
   as (events & raw & Ticks & Reply & Read).
 pose proof (SourcePromiseCallerPhysical.initialized mode fuel pins ds hash parts base gate
   jobs mid Mid) as Valid.
 destruct (ticks command _ _ _ Ticks mid next Valid Next eq_refl Busy)
   as (finished & last & Calls & Last & Reference & Same & Saved & Kept).
 assert (Run : call (position before (begin command))
   (position (PS.resumed finished 0) (done (reply command)))).
 { eapply SourcePromiseRecordCall.more; [exact First|].
   eapply SourcePromiseRecordProgress.append; [exact Calls|].
   eapply SourcePromiseRecordCall.more with (mid:=position (PS.resumed finished 0)
     (done (reply command))); [|constructor].
   eapply SourcePromiseRecordProgress.consume;
     [rewrite Same;exact Busy|exact Last|rewrite Reference;exact Reply]. }
 exists (PS.resumed finished 0),last. split; [exact Run|split].
 - eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs 0 key
     _ _ Run).
 - split; [apply SourceInstallCallerControl.same|split; [exact Last|split]].
   + rewrite Reference. exact Read.
   + split.
     * eapply SourcePromisePublishFootprint.append; [exact Frame|].
       eapply SourcePromisePublishFootprint.append; [exact Saved|].
       apply SourcePromisePublishFootprint.resumed.
     * exact (other_append key before mid finished Others Kept).
Qed.

Local Notation acquire := (SourceParallelRuntimeControlledAcquire.Call W.Value mode fuel
 pins ds hash parts base gate jobs 0 key).
Local Notation selected := SourcePromiseAcquirePrelude.SelfInstall.

Theorem next_claim before :
 key<length ds -> Prepared key (caller before) ->
 exists origin claimed,
 acquire before (C.scheduled W.Value before claimed) selected /\
 prefix origin /\
 call (position origin (begin take))
   (position claimed (done (SourcePromiseRecordCall.Taken true))) /\
 prefix claimed /\ PS.pending claimed 0=None /\ phase claimed=idle /\
 Ready claimed /\ SourcePromiseLookupAvailable.Before key (promises claimed) /\
 OtherRecords key (caller before) claimed /\
 Untouched ds (Datatypes.S key) claimed.
Proof.
 intros Bound (Prefix & Pending & Idle & Resources & Earlier & Fresh).
 destruct (answered (caller before) (SourceInstallPublicationControl.initial Body.Packet)
   peek Prefix Pending (Fresh key (Nat.le_refl _) Bound) eq_refl)
   as (origin & checked & Read & Seen & Available & Checked & Full & PeekFrame & OtherRead).
 destruct (answered origin checked take Seen Available Checked (Full eq_refl))
   as (claimed & last & Take & Actual & Clear & Last & Ignore & TakeFrame & OtherTake).
 assert (Run : SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs
   0 key (SourcePromiseAcquirePrelude.state (caller before) (SourcePromiseAcquirePrelude.Reading
      (begin peek)))
   (SourcePromiseAcquirePrelude.state claimed (SourcePromiseAcquirePrelude.Done selected))).
 { eapply SourcePromiseAcquirePrelude.append.
   - exact (SourcePromiseAcquirePrelude.read_lift mode fuel pins ds hash parts base gate jobs
       0 key _ _ Read).
   - eapply SourcePromiseAcquirePrelude.more; [apply SourcePromiseAcquirePrelude.absent|].
     eapply SourcePromiseAcquirePrelude.append.
     + exact (SourcePromiseAcquirePrelude.take_lift mode fuel pins ds hash parts base gate jobs
         0 key _ _ Take).
     + eapply SourcePromiseAcquirePrelude.more;
         [apply SourcePromiseAcquirePrelude.claimed|constructor]. }
 pose proof (SourcePromisePublishFootprint.append _ _ _ PeekFrame TakeFrame) as Frame.
 pose proof (other_append key (caller before) origin claimed OtherRead OtherTake) as Others.
 exists origin,claimed. split; [exact (conj Run eq_refl)|].
 split; [exact Seen|split; [exact Take|split; [exact Actual|split; [exact Clear|]]]].
 split.
 - exact (eq_trans (SourceParallelWorkerStopAcquired.acquire_phase mode fuel pins ds
     hash parts base gate jobs key _ _ Run) Idle).
 - split; [eapply SourcePromiseInstallerResources.publication; [exact Frame|exact Resources]|].
   split.
   + rewrite (proj1 (proj2 Frame)). exact Earlier.
   + split; [exact Others|exact (later ds key _ _ Fresh Others)].
Qed.
End Program.
End SourceParallelWorkerStopNextClaim.
Print Assumptions SourceParallelWorkerStopNextClaim.initialized.
Print Assumptions SourceParallelWorkerStopNextClaim.next_claim.
