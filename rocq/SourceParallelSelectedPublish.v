(** A selected worker publishes its own packet even if Main has already
    resolved the worker's promise to empty. Replay both record actions
    on the queue reached by the exceptional stop, retaining its actual
    scheduler transition and release activation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects
 SourceParallelSelectedClaim SourceParallelSelectedStopped SourceParallelSelectedResolve
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopReachable
 SourceParallelWorkerStopCaller SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerStopSuffix SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelPostCommitIO SourceParallelRuntimeCleanupTrace
 SourcePromiseCallerScheduler SourcePromiseFinePhase SourcePromiseFineSchedulerExecution
 SourcePromiseFineRecordAction SourcePromisePublishCall SourcePromiseCallerForeign
 SourcePromiseClaimAcquired SourceInstallPublicationControl SourceInstallPublicationArray
 SourceInstallCallerControl SourceInstallRecordState SourceTypedRefProtocol
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorState
 SourceSchedulerQueueActorPublicationStep SourceSchedulerQueueActorPacketOrigin
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerQueueActorCounterTicks
 SourceParallelRefinedQueueCountInvariant SourceSchedulerGlobalState SourceSchedulerGlobalSteps
 SourceSchedulerQueueActorRouting SourceSchedulerPublicationActivation
 SourcePublicationFrameHistory SourceDependencyGraph SourceReleaseFrameLifecycle
 SourceSchedulerReleaseTraversal SourceDeferredCallerProgram SourcePromiseConcreteRecordStep
 SourcePromiseSignalInstruction ExportRoundsSet.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedPublish.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Module Claim:=SourceParallelSelectedClaim.
Module Race:=SourceParallelSelectedStopped.
Module Resume:=SourceParallelSelectedResolve.
Module SC:=SourceParallelWorkerStopCaller.
Module SR:=SourceParallelWorkerStopReachable.
Module Phase:=SourcePromiseFinePhase.
Module Pub:=SourceInstallPublicationControl.
Module Arr:=SourceInstallPublicationArray.
Module Rec:=SourceInstallRecordState.
Module Call:=SourcePromisePublishCall.
Module Act:=SourcePromiseFineRecordAction.
Module Origin:=SourceSchedulerQueueActorPacketOrigin.
Module AX:=SourceSchedulerQueueActorAmbientExecution.
Module Queue:=SourceSchedulerQueueActorState.
Module F:=SourcePromiseCallerForeign.
Module KCall:=SourceInstallCallerControl.
Module Fit:=SourceParallelRefinedQueueCountInvariant.
Module Counter:=SourceSchedulerQueueActorCounterTicks.
Module Frame:=SourceReleaseFrameLifecycle.
Module Active:=SourceSchedulerQueueActorAmbientCalls.
Module Event:=SourcePublicationFrameHistory.
Module DP:=SourceDeferredCallerProgram.

Definition scheduler s:=Body.scheduler (Fine.body (PS.shared s)).
Definition publishing packet:=
 Pub.mkState Body.Packet
   (P.update (Pub.reference Body.Packet Claim.held) 1 (P.WaitingSwap (Rec.Done Body.Packet packet)))
   (Pub.Publishing 1) [].
Definition published packet:=
 Pub.mkState Body.Packet
   (P.mkState (Some (Rec.Done Body.Packet packet))
     (P.replace (P.threads (Pub.reference Body.Packet (publishing packet))) 1
       (P.Returned (inl (Rec.Taken Body.Packet)))))
   Pub.Spent [1].
Definition swap packet : P.Event (Rec.RecordState Body.Packet) bool :=
 P.Swapped 1 (Rec.Taken Body.Packet) (Rec.Done Body.Packet packet).

Lemma actions packet :
 Act.run (Act.Publish 1 packet) Claim.held=Some (publishing packet,P.Silent) /\
 Act.run (Act.Tick 1) (publishing packet)=Some (published packet,swap packet) /\
 Pub.ticket Body.Packet (published packet)=Pub.Spent /\
 Pub.completed Body.Packet (published packet)=[1] /\
 P.cell (Pub.reference Body.Packet (published packet))=Some (Rec.Done Body.Packet packet).
Proof. repeat split;reflexivity. Qed.

Definition frames q:=SourceSchedulerGlobalState.frames Body.Packet (Counter.scheduler Body.Packet q).
Definition activated q:=nth_error (frames q) 0=
 Some (Frame.mkSlot (SourceSchedulerReleaseTraversal.initial []) true).
Definition returned q:=
 (exists answer,Queue.actors Body.Packet q 1=Queue.Ready (DP.Return answer)) /\
 Active.Free Body.Packet 1 q.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation caller := (C.caller W.Value).
Local Notation records := Resume.records.
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate 2).
Local Notation good := (Queue.Valid Body.Packet hash base gate ds 2).
Local Notation quiet := (Queue.Quiet Body.Packet).
Local Notation physical := (X.Step Body.Packet hash base gate ds 2).
Local Notation publish := (Call.Runs mode fuel pins ds hash parts base gate 2 1 0).

Lemma fit sharedId noMark tStart k total times ms ns flush error out :
 Race.Interrupted mode fuel pins d hash parts base gate sharedId noMark tStart k total
   times ms ns flush error out ->
 good (scheduler (caller out)) /\ quiet (scheduler (caller out)) /\ returned (scheduler (caller out)).
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Report & Loop & Caught & written & actors & mid & Stop & First & Second & Walk & EffectsNow).
 pose proof (SI.initialized_entry_fit mode fuel pins ds hash parts base gate 2 sharedId
   noMark (Datatypes.S k) SR.idle_programs _ old [2;2;2] entry true SS.ExceptionalStop
   Run Lock) as Valid.
 pose proof (SC.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k) total
   0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 destruct (SC.transport hash base gate ds 2 entry tStart [0;1] written failed true
   SS.ExceptionalStop Frame Valid) as [Start _].
 pose proof (SI.preserved hash base gate ds 2 _ _ _ Stop Start) as EndState.
 rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
 destruct EndState as [[Absent [[ValidNow [QuietNow _]] [Workers _]]] _].
 split;[exact ValidNow|split;[exact QuietNow|]].
 exact (Fit.task_at (SS.view mid) 1 _ First (Workers 1 ltac:(discriminate))).
Qed.

Lemma row :
 nth_error (SourceDependencyGraph.run hash base gate ds 2) 0=Some [].
Proof.
 destruct (SourceDependencyGraph.source hash base gate ds 2 0 (Nat.le_refl 1))
   as (deps & At & Unique & Sorted & Bounds & _).
 destruct deps as [|key tail];[exact At|].
 inversion Bounds as [|? ? [Positive Inside] _];subst. cbn in Inside. lia.
Qed.

Lemma release_active q prior packet :
 Event.activate Body.Packet (SourceDependencyGraph.run hash base gate ds 2) 0
   (swap packet) prior=Some (frames q) -> activated q.
Proof.
 unfold swap,Event.activate,Frame.activate. rewrite row.
 destruct prior as [|slot rest];[discriminate|].
 intro Update. injection Update as Eq. unfold activated. rewrite <-Eq. reflexivity.
Qed.

Lemma move s cell action next event :
 good (scheduler s) -> quiet (scheduler s) -> records s=[cell] ->
 Act.run action cell=Some (next,event) ->
 exists q, physical (scheduler s) q /\
 Origin.records Body.Packet q=ExportRoundsSet.set (Pub.State Body.Packet) (records s) 0 next /\
 good q /\ quiet q /\
 (returned (scheduler s)->returned q) /\
 Claim.buffer q=Claim.buffer (scheduler s) /\
 Event.activate Body.Packet (SourceDependencyGraph.run hash base gate ds 2) 0 event
   (frames (scheduler s))=Some (frames q).
Proof.
 intros Valid Quiet Cells Action.
 assert (Array:Arr.Step Body.Packet (records s) (0,event)
   (ExportRoundsSet.set (Pub.State Body.Packet) (records s) 0 next)).
 { eapply Arr.indexed with (before:=cell);[rewrite Cells;reflexivity|].
   eapply Act.actual;exact Action. }
 destruct (SourceSchedulerPublicationActivation.available Body.Packet hash base gate
   ds 2 (scheduler s) 0 event _ Valid Array) as (slots & Activate).
 set (q:=SourcePromiseConcreteRecordStep.installed (scheduler s) 0 next event slots).
 assert (Transition:physical (scheduler s) q).
 { unfold q,SourcePromiseConcreteRecordStep.installed. apply X.routing.
   apply SourceSchedulerQueueActorRouting.scheduler.
   eapply SourceSchedulerGlobalSteps.publication;[exact Array|exact Activate]. }
 destruct (X.one Body.Packet hash base gate ds 2 _ _ Transition Valid Quiet)
   as (FitNow & Ready & _).
 exists q. split;[exact Transition|split;[reflexivity|split;[exact FitNow|split;[exact Ready|]]]].
 split;[intro Prev;exact Prev|split;[reflexivity|exact Activate]].
Qed.

Theorem issue before packet :
 good (scheduler before) -> quiet (scheduler before) ->
 returned (scheduler before) -> Claim.Unused before -> records before=[Claim.held] ->
 Resume.phase before=Phase.Ready 0 packet -> PS.pending before 1=None ->
 exists after,
 publish packet (Call.state before Call.Begin) (Call.state after Call.Done) /\
 records after=[published packet] /\ Resume.phase after=Phase.Idle /\
 PS.pending after 1=None /\ Resume.array after=Resume.array before /\
 Body.waiting (Fine.body (PS.shared after))=Body.waiting (Fine.body (PS.shared before)) /\
 good (scheduler after) /\ quiet (scheduler after) /\
 returned (scheduler after) /\ Claim.Unused after /\ activated (scheduler after).
Proof.
 intros Valid Quiet Returning [Wait Empty] Cells Ready Free.
 destruct (actions packet) as (Start & Exchange & _).
 destruct (move before Claim.held (Act.Publish 1 packet) _ _ Valid Quiet Cells Start)
   as (a & Invoke & Invoked & AValid & AQuiet & AReturn & AEmpty & AFrames).
 set (mid:=PS.recorded before (Act.Publish 1 packet) a
   (KCall.replace (PS.pending before) 1 (Some 0))).
 assert (Issued:records mid=[publishing packet]).
 { change (Origin.records Body.Packet a=[publishing packet]). rewrite Invoked,Cells. reflexivity. }
 destruct (move mid (publishing packet) (Act.Tick 1) _ _ AValid AQuiet Issued Exchange)
   as (b & Tick & Ticked & BValid & BQuiet & BReturn & BEmpty & BFrames).
 set (done:=PS.recorded mid (Act.Tick 1) b (PS.pending mid)).
 assert (Written:records done=[published packet]).
 { change (Origin.records Body.Packet b=[published packet]). rewrite Ticked,Issued. reflexivity. }
 exists (PS.resumed done 1). split.
 - eapply Call.more with (mid:=Call.state mid Call.Waiting).
   + unfold mid. eapply Call.invoke with (cell:=Claim.held) (next:=publishing packet)
       (event:=P.Silent).
     * exact Free.
     * exact Ready.
     * change (nth_error (records before) 0=Some Claim.held). rewrite Cells. reflexivity.
     * exact Start.
     * apply AX.primitive. exact Invoke.
     * exact Invoked.
   + eapply Call.more with (mid:=Call.state done Call.Waiting).
     * apply Call.interleave. unfold done.
       eapply F.tick with (key:=0) (cell:=publishing packet) (next:=published packet)
         (event:=swap packet).
       -- change (nth_error (records mid) 0=Some (publishing packet)). rewrite Issued. reflexivity.
       -- exact Exchange.
       -- apply AX.primitive. exact Tick.
       -- exact Ticked.
     * eapply Call.more;[|constructor].
       eapply Call.returned with (cell:=published packet) (old:=Rec.Taken Body.Packet).
       -- reflexivity.
       -- change (nth_error (records done) 0=Some (published packet)). rewrite Written. reflexivity.
       -- reflexivity.
 - split;[exact Written|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
   split;[reflexivity|split;[exact BValid|split;[exact BQuiet|]]].
   split;[exact (BReturn (AReturn Returning))|split].
   + split;[exact Wait|exact (eq_trans BEmpty (eq_trans AEmpty Empty))].
   + exact (release_active b _ packet BFrames).
Qed.

Definition Published before result after :=
 exists ready,
 Resume.AfterStop mode fuel pins d hash parts base gate before result ready /\
 publish (Resume.packet d hash parts result) (Call.state ready Call.Begin) (Call.state after Call.Done) /\
 history before after /\
 records after=[published (Resume.packet d hash parts result)] /\
 Resume.phase after=Phase.Idle /\ PS.pending after 1=None /\
 Resume.array after=[Resume.ignored result] /\
 good (scheduler after) /\ quiet (scheduler after) /\
 returned (scheduler after) /\ Claim.Unused after /\ activated (scheduler after).

Theorem published_fault sharedId tStart k total times ms ns flush error :
 0<parts -> exists stopped result after,
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 Published (caller stopped) result after /\
 Q.stored D.Slot (Resume.ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (Resume.resumed_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (stopped & result & ready & RaceRun & Stopped & Finished & Tick & Stored).
 destruct (fit _ _ _ _ _ _ _ _ _ _ _ RaceRun) as (Valid & Quiet & Returning).
 pose proof Finished as Prior.
 destruct Prior as (computed & resolved & Check & Phase1 & Resolve & Phase2 & Read &
   Path & Ready & Filled & Cells & Free & Unused & Frame).
 change (scheduler ready=scheduler (caller stopped)) in Frame.
 rewrite <-Frame in Valid,Quiet,Returning.
 destruct (issue ready _ Valid Quiet Returning Unused Cells Ready Free)
   as (after & Run & Written & Idle & Pending & Array & Wait & Post).
 exists stopped,result,after. split;[exact RaceRun|split;[exact Stopped|split;[|exact Stored]]].
 exists ready. split;[exact Finished|split;[exact Run|split]].
 - eapply SourcePromiseClaimAcquired.append;[exact Path|].
   exact (Call.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ _ Run).
 - exact (conj Written (conj Idle (conj Pending (conj (eq_trans Array Filled) Post)))).
Qed.
End Program.
End SourceParallelSelectedPublish.
Print Assumptions SourceParallelSelectedPublish.published_fault.
