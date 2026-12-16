(** Installer resumed after serial resolveAll at key zero. The release
    row is empty, but the array, publication history and job count can
    have arbitrary sizes. The first resolver tick loses to Main. Reads
    of later keys see their actual cleanup cells, even when the checker
    asks about several declarations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import
 ExportRoundsSet
 SourceDeferredBase
 SourceDeferredCallerProgram
 SourceDependencyGraph
 SourceDiagnosticInstallPacket
 SourceInstallCallerControl
 SourceInstallPublicationArray SourceInstallPublicationArrayValid
 SourceInstallPublicationControl SourceInstallRecordState
 SourceParallelRefinedNotificationTransport
 SourceParallelSelectedClaim
 SourceParallelSelectedPublish
 SourceParallelSelectedRelease
 SourceParallelSelectedResolve
 SourceParallelWorkerStopCleanup
 SourcePromiseCallerForeign
 SourcePromiseCallerGoodB
 SourcePromiseCallerReleaseControlled
 SourcePromiseCheckingProgress SourcePromiseForeignScheduler SourcePromiseClaimedPhase
 SourcePromiseConcreteRecordStep
 SourcePromiseFinePhase
 SourcePromiseFineRecordAction
 SourcePromiseGoodBInstruction
 SourcePromiseGoodBProgress
 SourcePromiseInstallerControlled
 SourcePromisePublishCall
 SourcePromiseResolverControl
 SourcePromiseSignalInstruction
 SourcePromiseSlotProgram
 SourcePublicationFrameHistory
 SourceReleaseFrameLifecycle
 SourceSchedulerGlobalSteps
 SourceSchedulerPublicationActivation
 SourceSchedulerQueueActorAmbientExecution
 SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorRouting
 SourceSchedulerQueueActorState
 SourceSchedulerReleaseControl
 Syntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerCleanupInstaller.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Import SourceParallelSelectedResolve SourceParallelSelectedPublish.

Definition Holding s tail :=
 records s=SourceParallelSelectedClaim.held::tail /\
 phase s=SourcePromiseFinePhase.Idle /\ PS.pending s 1=None /\
 SourceParallelSelectedClaim.Unused s.

Lemma winner_many n runtime : Serial n runtime -> slots runtime=repeat mainCell n.
Proof.
 intros (cell & Run & Stored & Done & Array).
 change (Some mainCell=Some cell) in Run. injection Run as Same.
 subst cell. exact Array.
Qed.

Lemma readable_many result n i :
 D.slot (ignored result::repeat mainCell n) i=Some (nth_error (D.empty::repeat D.empty n) i).
Proof.
 destruct i as [|i];[reflexivity|].
 change (D.slot (repeat mainCell n) i=Some (nth_error (repeat D.empty n) i)).
 revert i. induction n as [|n IH];intros [|i];try reflexivity.
 exact (IH i).
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs:nat).
Local Notation ds := (d::rest).
Local Notation finalCells := (repeat mainCell (length rest)).
Local Notation answers := (D.empty::repeat D.empty (length rest)).
Local Notation resolution := (SourcePromiseResolverControl.Runs mode fuel pins ds hash parts 1 0).
Local Notation reads := (SourcePromiseCallerGoodB.Runs mode fuel pins ds hash parts base gate jobs 1 0).
Local Notation program := (SourcePromiseFinePhase.goodB ds hash parts 0).
Local Notation make := (SourceDiagnosticInstallPacket.make 0).
Local Notation good := (SourceSchedulerQueueActorState.Valid Body.Packet hash base gate ds jobs).
Local Notation quiet := (SourceSchedulerQueueActorState.Quiet Body.Packet).
Local Notation physical := (X.Step Body.Packet hash base gate ds jobs).
Local Notation publish := (SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs 1 0).
Local Notation install := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs 1 0).
Local Notation noDependents := (nth_error (SourceDependencyGraph.run hash base gate ds jobs) 0=Some []).

Lemma ticket before tail :
 good (scheduler before) -> Holding before tail ->
 SourcePromiseForeignScheduler.Valid (PS.shared before) /\
 SourcePromiseClaimedPhase.Owns (Fine.records (PS.shared before)) 1 0.
Proof.
 intros Valid [Cells _]. split.
 - exact (SourceInstallPublicationArrayValid.history Body.Packet _ _ _
     (SourceSchedulerQueueActorPacketOrigin.history Body.Packet hash base gate ds jobs _ Valid)
     (SourceInstallPublicationArrayValid.initial Body.Packet _)).
 - exists SourceParallelSelectedClaim.held.
   unfold records in Cells. rewrite Cells. split;reflexivity.
Qed.

Lemma resolve_head computed result :
 phase computed=SourcePromiseFinePhase.Resolve 0 result -> array computed=(mainCell::finalCells) ->
 exists resolved,
 resolution result computed resolved /\
 phase resolved=SourcePromiseFinePhase.GoodB 0 result (program result) /\
 array resolved=(ignored result::finalCells) /\
 Body.scheduler (Fine.body (PS.shared resolved))=Body.scheduler (Fine.body (PS.shared computed)) /\
 PS.pending resolved=PS.pending computed /\ SourcePromiseSignalInstruction.wait resolved=SourcePromiseSignalInstruction.wait computed.
Proof.
 intros Phase Cells.
 set (started:=SourcePromiseResolverControl.working 1 computed (SourceParallelSelectedResolve.pending result::finalCells) (SourcePromiseFinePhase.Active 0 result)).
 set (done:=SourcePromiseResolverControl.working 1 started (ignored result::finalCells) (SourcePromiseFinePhase.Active 0 result)).
 set (ready:=SourcePromiseResolverControl.working 1 done (ignored result::finalCells) (SourcePromiseFinePhase.GoodB 0 result (program result))).
 destruct (lost result) as (Invoke & Tick & Stored & Ended & Other).
 exists ready. split;[|repeat split;reflexivity].
 unfold array in Cells. unfold phase in Phase.
 eapply SourcePromiseResolverControl.more with (mid:=started).
 - unfold started. apply SourcePromiseResolverControl.advance.
   + left. exact Phase.
   + rewrite Phase,Cells.
     change (SourcePromiseFinePhase.Step mode fuel pins ds hash parts 1 (mainCell::finalCells) (SourcePromiseFinePhase.Resolve 0 result)
       (ExportRoundsSet.set (Q.State D.Slot) (mainCell::finalCells) 0 (SourceParallelSelectedResolve.pending result))
       (SourcePromiseFinePhase.Active 0 result)).
     eapply SourcePromiseFinePhase.invoke;[reflexivity|exact Invoke].
 - eapply SourcePromiseResolverControl.more with (mid:=done).
   + unfold done. apply SourcePromiseResolverControl.advance.
     * right. reflexivity.
     * change (SourcePromiseFinePhase.Step mode fuel pins ds hash parts 1 (SourceParallelSelectedResolve.pending result::finalCells) (SourcePromiseFinePhase.Active 0 result)
         (ExportRoundsSet.set (Q.State D.Slot) (SourceParallelSelectedResolve.pending result::finalCells) 0 (ignored result))
         (SourcePromiseFinePhase.Active 0 result)).
       eapply SourcePromiseFinePhase.tick;[reflexivity|exact Tick].
   + eapply SourcePromiseResolverControl.more with (mid:=ready).
     * unfold ready. apply SourcePromiseResolverControl.advance.
       -- right. reflexivity.
       -- change (SourcePromiseFinePhase.Step mode fuel pins ds hash parts 1 (ignored result::finalCells) (SourcePromiseFinePhase.Active 0 result)
            (ignored result::finalCells) (SourcePromiseFinePhase.GoodB 0 result (program result))).
          eapply SourcePromiseFinePhase.resolved;[reflexivity|exact Ended].
     * constructor.
Qed.

(** Every read is callable after cleanup, including out-of-range indices.
    This computes the actual boolean consumed by the packet constructor. *)
Lemma read_program result (code:SourcePromiseSlotProgram.Program bool) :
 forall before,phase before=SourcePromiseFinePhase.GoodB 0 result code -> array before=(ignored result::finalCells) ->
 exists after, reads result before after /\
 phase after=SourcePromiseFinePhase.Ready 0 (make result (SourcePromiseSlotProgram.interpret bool code answers)) /\
 Fine.body (PS.shared after)=Fine.body (PS.shared before) /\
 PS.pending after=PS.pending before.
Proof.
 induction code as [value|index next IH];intros before At Cells;unfold phase in At.
 - exists (SourcePromiseCallerGoodB.local before 1 (SourcePromiseFinePhase.Ready 0 (make result value))). split.
   + eapply SourcePromiseCallerGoodB.query;[rewrite At;apply SourcePromiseGoodBInstruction.packet|constructor].
   + split;[apply SourcePromiseGoodBProgress.selected|].
     split;[apply SourcePromiseGoodBProgress.body|reflexivity].
 - set (answer:=nth_error answers index).
   set (mid:=SourcePromiseCallerGoodB.local before 1 (SourcePromiseFinePhase.GoodB 0 result (next answer))).
   destruct (IH answer mid (SourcePromiseGoodBProgress.selected before 1 _) Cells)
     as (after & Rest & Ready & Frame & Pending).
   exists after. split.
   + eapply SourcePromiseCallerGoodB.query with (phase:=SourcePromiseFinePhase.GoodB 0 result (next answer)).
     * rewrite At. apply SourcePromiseGoodBInstruction.read. change (D.slot (array before) index=Some answer).
       rewrite Cells. apply readable_many.
     * exact Rest.
   + exact (conj Ready (conj (eq_trans Frame (SourcePromiseGoodBProgress.body before 1 (SourcePromiseFinePhase.GoodB 0 result (next answer)))) Pending)).
Qed.

Definition packet_for result := make result (SourcePromiseSlotProgram.interpret bool (program result) answers).

Lemma release_head q prior packet : noDependents ->
 SourcePublicationFrameHistory.activate Body.Packet (SourceDependencyGraph.run hash base gate ds jobs) 0
   (swap packet) prior=Some (frames q) -> activated q.
Proof.
 unfold swap,SourcePublicationFrameHistory.activate,SourceReleaseFrameLifecycle.activate. intro Row. rewrite Row.
 destruct prior as [|slot remaining];[discriminate|].
 intro Update. injection Update as Eq. unfold activated. rewrite <-Eq. reflexivity.
Qed.

Lemma move_head s tail cell action next event :
 good (scheduler s) -> quiet (scheduler s) -> records s=cell::tail ->
 SourcePromiseFineRecordAction.run action cell=Some (next,event) ->
 exists q, physical (scheduler s) q /\
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet q=ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet) (records s) 0 next /\
 good q /\ quiet q /\
 (SourceParallelSelectedPublish.returned (scheduler s)->SourceParallelSelectedPublish.returned q) /\
 SourceParallelSelectedClaim.buffer q=SourceParallelSelectedClaim.buffer (scheduler s) /\
 SourcePublicationFrameHistory.activate Body.Packet (SourceDependencyGraph.run hash base gate ds jobs) 0 event
   (frames (scheduler s))=Some (frames q).
Proof.
 intros Valid Quiet Cells Action.
 assert (Array:SourceInstallPublicationArray.Step Body.Packet (records s) (0,event)
   (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet) (records s) 0 next)).
 { eapply SourceInstallPublicationArray.indexed with (before:=cell);[rewrite Cells;reflexivity|].
   eapply SourcePromiseFineRecordAction.actual;exact Action. }
 destruct (SourceSchedulerPublicationActivation.available Body.Packet hash base gate
   ds jobs (scheduler s) 0 event _ Valid Array) as (slots & Activate).
 set (q:=SourcePromiseConcreteRecordStep.installed (scheduler s) 0 next event slots).
 assert (Transition:physical (scheduler s) q).
 { unfold q,SourcePromiseConcreteRecordStep.installed. apply X.routing.
   apply SourceSchedulerQueueActorRouting.scheduler.
   eapply SourceSchedulerGlobalSteps.publication;[exact Array|exact Activate]. }
 destruct (X.one Body.Packet hash base gate ds jobs _ _ Transition Valid Quiet)
   as (FitNow & Ready & _).
 exists q. split;[exact Transition|split;[reflexivity|split;[exact FitNow|split;[exact Ready|]]]].
 split;[intro Prev;exact Prev|split;[reflexivity|exact Activate]].
Qed.

Lemma issue_head before tail packet : noDependents ->
 good (scheduler before) -> quiet (scheduler before) ->
 SourceParallelSelectedPublish.returned (scheduler before) -> SourceParallelSelectedClaim.Unused before -> records before=SourceParallelSelectedClaim.held::tail ->
 SourceParallelSelectedResolve.phase before=SourcePromiseFinePhase.Ready 0 packet -> PS.pending before 1=None ->
 exists after,
 publish packet (SourcePromisePublishCall.state before SourcePromisePublishCall.Begin) (SourcePromisePublishCall.state after SourcePromisePublishCall.Done) /\
 records after=published packet::tail /\ SourceParallelSelectedResolve.phase after=SourcePromiseFinePhase.Idle /\
 PS.pending after 1=None /\ SourceParallelSelectedResolve.array after=SourceParallelSelectedResolve.array before /\
 Body.waiting (Fine.body (PS.shared after))=Body.waiting (Fine.body (PS.shared before)) /\
 good (scheduler after) /\ quiet (scheduler after) /\
 SourceParallelSelectedPublish.returned (scheduler after) /\ SourceParallelSelectedClaim.Unused after /\ activated (scheduler after).
Proof.
 intros Row Valid Quiet Returning [Wait Empty] Cells Ready Free.
 destruct (actions packet) as (Start & Exchange & _).
 destruct (move_head before tail SourceParallelSelectedClaim.held (SourcePromiseFineRecordAction.Publish 1 packet) _ _ Valid Quiet Cells Start)
   as (a & Invoke & Invoked & AValid & AQuiet & AReturn & AEmpty & AFrames).
 set (mid:=PS.recorded before (SourcePromiseFineRecordAction.Publish 1 packet) a
   (SourceInstallCallerControl.replace (PS.pending before) 1 (Some 0))).
 assert (Issued:records mid=publishing packet::tail).
 { change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet a=publishing packet::tail). rewrite Invoked,Cells. reflexivity. }
 destruct (move_head mid tail (publishing packet) (SourcePromiseFineRecordAction.Tick 1) _ _ AValid AQuiet Issued Exchange)
   as (b & Tick & Ticked & BValid & BQuiet & BReturn & BEmpty & BFrames).
 set (done:=PS.recorded mid (SourcePromiseFineRecordAction.Tick 1) b (PS.pending mid)).
 assert (Written:records done=published packet::tail).
 { change (SourceSchedulerQueueActorPacketOrigin.records Body.Packet b=published packet::tail). rewrite Ticked,Issued. reflexivity. }
 exists (PS.resumed done 1). split.
 - eapply SourcePromisePublishCall.more with (mid:=SourcePromisePublishCall.state mid SourcePromisePublishCall.Waiting).
   + unfold mid. eapply SourcePromisePublishCall.invoke with (cell:=SourceParallelSelectedClaim.held) (next:=publishing packet)
       (event:=P.Silent).
     * exact Free.
     * exact Ready.
     * change (nth_error (records before) 0=Some SourceParallelSelectedClaim.held). rewrite Cells. reflexivity.
     * exact Start.
     * apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Invoke.
     * exact Invoked.
   + eapply SourcePromisePublishCall.more with (mid:=SourcePromisePublishCall.state done SourcePromisePublishCall.Waiting).
     * apply SourcePromisePublishCall.interleave. unfold done.
       eapply SourcePromiseCallerForeign.tick with (key:=0) (cell:=publishing packet) (next:=published packet)
         (event:=swap packet).
       -- change (nth_error (records mid) 0=Some (publishing packet)). rewrite Issued. reflexivity.
       -- exact Exchange.
       -- apply SourceSchedulerQueueActorAmbientExecution.primitive. exact Tick.
       -- exact Ticked.
     * eapply SourcePromisePublishCall.more;[|constructor].
       eapply SourcePromisePublishCall.returned with (cell:=published packet) (old:=SourceInstallRecordState.Taken Body.Packet).
       -- reflexivity.
       -- change (nth_error (records done) 0=Some (published packet)). rewrite Written. reflexivity.
       -- reflexivity.
 - split;[exact Written|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
   split;[reflexivity|split;[exact BValid|split;[exact BQuiet|]]].
   split;[exact (BReturn (AReturn Returning))|split].
   + split;[exact Wait|exact (eq_trans BEmpty (eq_trans AEmpty Empty))].
   + exact (release_head b _ packet Row BFrames).
Qed.

Lemma release_empty s :
 SourceParallelSelectedPublish.returned (scheduler s) -> SourceParallelSelectedClaim.buffer (scheduler s)=[] ->
 SourceParallelSelectedPublish.activated (scheduler s) ->
 SourcePromiseCallerReleaseControlled.Executed ds hash base gate jobs 1 0 s (SourceParallelSelectedRelease.released s) None.
Proof.
 intros [[answer At] Free] Empty Active. split;[|reflexivity].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.begin with (deps:=[]);[exact Active|exact Empty]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.collected;[exact Active|reflexivity]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.enter;[exact At|exact Free]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.finish;exact (SourceParallelSelectedRelease.empty_tail _ Empty)|constructor].
Qed.

Definition Completed before tail result after :=
 install before after (packet_for result) None /\
 records after=published (packet_for result)::tail /\
 array after=ignored result::finalCells /\
 phase after=SourcePromiseFinePhase.Idle /\ PS.pending after 1=None /\
 SourcePromiseSignalInstruction.wait after=SourceParallelSelectedRelease.gave /\
 SourceSchedulerQueueActorState.actors Body.Packet (scheduler after) 1=
   SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return None).

Theorem complete before tail :
 0<parts -> noDependents ->
 Holding before tail -> array before=repeat mainCell (length ds) ->
 good (scheduler before) -> quiet (scheduler before) -> SourceParallelSelectedPublish.returned (scheduler before) ->
 exists result after, Completed before tail result after.
Proof.
 intros Positive Row (Records & Idle & Free & Wait & Empty) Initial Valid Quiet Returning.
 destruct (SourcePromiseCheckingProgress.complete mode fuel pins ds hash parts base gate
   jobs 1 0 before d Positive eq_refl Idle ltac:(intros i Impossible;lia))
   as (computed & result & Check & Phase & BodyFrame & Pending).
 assert (Cells:array computed=mainCell::finalCells).
 { unfold array. rewrite BodyFrame. exact Initial. }
 destruct (resolve_head computed result Phase Cells)
   as (resolved & Resolve & Done & Filled & Same & Stable & Keep).
 destruct (read_program result (program result) resolved Done Filled)
   as (ready & Good & Ready & Complete & Finish).
 assert (Frame:scheduler ready=scheduler before).
 { unfold scheduler. rewrite Complete,Same,BodyFrame. reflexivity. }
 assert (Available:SourceParallelSelectedClaim.Unused ready).
 { split.
   - unfold SourcePromiseSignalInstruction.wait in *. rewrite Complete,Keep,BodyFrame. exact Wait.
   - change (SourceParallelSelectedClaim.buffer (scheduler ready)=[]). rewrite Frame. exact Empty. }
 assert (Owned:records ready=SourceParallelSelectedClaim.held::tail).
 { unfold records,Fine.records. unfold scheduler in Frame. rewrite Frame. exact Records. }
 assert (Clear:PS.pending ready 1=None) by (rewrite Finish,Stable,Pending;exact Free).
 rewrite <-Frame in Valid,Quiet,Returning.
 destruct (issue_head ready tail (packet_for result) Row Valid Quiet Returning Available Owned Ready Clear)
   as (written & Publish & Written & IdleNow & PendingNow & Array & Waiting & ValidNow &
     QuietNow & Returned & [WaitNow EmptyNow] & Active).
 set (signalled:=SourceParallelSelectedRelease.signalled written).
 pose proof (SourceParallelSelectedRelease.signal written WaitNow) as Signal.
 pose proof (release_empty signalled Returned EmptyNow Active) as ReleaseRun.
 exists result,(SourceParallelSelectedRelease.released signalled). split.
 - exists computed,resolved,ready,result,
     (SourcePromiseSlotProgram.interpret bool (program result) answers).
   split;[reflexivity|split;[exact Check|split;[exact Phase|split;[exact Resolve|]]]].
   split;[exact Good|]. exists written,signalled.
   exact (conj Publish (conj Signal ReleaseRun)).
 - split;[exact Written|split].
   + change (array written=ignored result::finalCells). rewrite Array.
     unfold array. rewrite Complete. exact Filled.
   + split;[exact IdleNow|split;[exact PendingNow|split;[reflexivity|]]].
     exact (SourceParallelSelectedRelease.empty_tail _ EmptyNow).
Qed.
End Program.
End SourceParallelWorkerCleanupInstaller.
Print Assumptions SourceParallelWorkerCleanupInstaller.complete.
