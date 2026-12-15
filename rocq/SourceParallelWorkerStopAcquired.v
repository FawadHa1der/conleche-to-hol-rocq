(** ParInstall.lean 994-1024. Keep the actual calls of commitLoop, including
    a successful peek, waitDone, and the timed marking-free self installer.
    The loop can mutate the scheduler and publish promises. It leaves the
    stop reference untouched and returns the main resolver to Idle.

    The worker prefix here is the claim machine up to RegisterDrain.
    Acquire allows arbitrary foreign scheduler effects, so the old queue
    invariant indexed by worker PCs cannot simply be transported. We use
    the actual final queue tests for the four uncontended main instructions.
    The resulting finite witness agrees with the older mixed Sync and its
    optional cleanup at the same runtime. No fairness, worker publication
    by the enclosing task PCs, or general interleaving refinement is claimed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceLiveCommands SourceIOEffects
 SourceParallelWorkerStopCaller SourceParallelWorkerStopCleanup SourceParallelWorkerStopOpen
 SourceParallelWorkerStopSuffix SourceParallelWorkerStopSuffixInvariant
 SourceParallelWorkerClaimMachine SourceParallelWorkerRefinedFoundation
 SourceParallelRefinedNotificationTransport SourceParallelRefinedStopInvariant
 SourceParallelRefinedStopWorkerFrames SourceParallelCallerMachine SourceParallelInstallBody
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledGet
 SourceParallelRuntimeControlledAcquire SourceParallelRuntimeControlledWait
 SourceParallelRuntimeControlledCommit SourceParallelRuntimeControlledSelfTiming
 SourceParallelRuntimeControlledTiming SourceParallelRuntimeSelfControl
 SourceParallelRuntimeControlledLive SourceParallelRuntimeControlledInstall
 SourceParallelRuntimeControlledDefer SourceParallelRuntimeCounterControl
 SourceParallelRuntimeMachine SourceParallelRuntimeMixedLive SourceParallelRuntimeReferences
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeControlledStopFlag
 SourceParallelRuntimeControlledStopNotify SourceParallelRuntimeStopControlCleanup
 SourceParallelRuntimeCleanupWalk SourceParallelRuntimeCleanupTrace
 SourcePromiseAcquirePrelude SourcePromiseRecordCallerState SourcePromiseRecordCall
 SourcePromiseCallerScheduler SourcePromiseCallerPhysical SourcePromiseCallerForeign
 SourcePromiseClaimAcquired SourcePromiseTakeReturned SourcePromiseCallerRecordHistory
 SourceInstallPublicationArray SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourcePromiseInstallerControlled SourcePromiseInstallerControlledTail SourcePromiseCallerChecking
 SourcePromiseResolverControl SourcePromiseCallerGoodB SourcePromisePublishCall
 SourcePromiseSignalInstruction SourcePromiseCallerReleaseControlled SourcePromiseCallerControlledDefer
 SourcePromiseCallerPromiseHistory SourcePromiseClaimedScheduler SourcePromiseSchedulerAvailability
 SourcePromisePhaseAvailability SourcePromiseResolverProgress SourcePromiseArrayHistory
 SourceSchedulerMutex SourceSchedulerStopControl SourceSchedulerControlledStopNotify
 SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefTickRuns
 SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapFinishControl
 SourceParallelInstallSpawnPrefix SourceParallelTaskRegistration SourceParallelTaskEffects
 SourceParallelTaskReport SourceParallelCommitCatchProgram SourceParallelPostCommitControl
 SourceParallelPostCommitProgram SourceParallelPostCommitIO SourcePromiseReportedProgram
 SourcePublishedCommit SourceDiagnosticParallelCommit.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopAcquired.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Definition phase caller := Fine.workers (PS.shared caller) 0.
Definition caller := C.caller W.Value.
Definition stop := C.stop W.Value.
Definition scheduler s := SourcePromiseCallerPhysical.scheduler (caller s).
Definition lock s := SourceSchedulerStopControl.mutex Body.Packet (scheduler s).
Definition Uncontended s :=
 SourceSchedulerStopControl.Ready Body.Packet 0 (scheduler s) /\
 (M.threads (lock s) 0=M.Idle \/ M.threads (lock s) 0=M.Released) /\
 M.owner (lock s)=None.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs:nat).

Local Notation initialized := (PS.Runs mode fuel pins ds hash parts base gate jobs
 (PS.initial ds hash base gate jobs)).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation idle := (SourcePromiseFinePhase.Idle).

Lemma acquire_phase key a b :
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs 0 key a b ->
 phase (SourcePromiseAcquirePrelude.machine b) = phase (SourcePromiseAcquirePrelude.machine a).
Proof.
 intro Run. induction Run as [s|s mid out First Rest IH]; [reflexivity|].
 rewrite IH. destruct First as [before after Read|before after Read|q packet|q|q answer];
   try reflexivity;
   exact (SourcePromiseRecordCallerState.phase_one mode fuel pins ds hash parts base gate jobs
     0 key _ _ Read).
Qed.

Lemma wait_step key a b :
 SourceParallelRuntimeControlledWait.Step W.Value mode fuel pins ds hash parts base gate jobs 0 key a b ->
 let before := SourceParallelRuntimeControlledWait.machine W.Value a in
 let after := SourceParallelRuntimeControlledWait.machine W.Value b in
 stop after = stop before /\ phase (caller after) = phase (caller before).
Proof.
 intro Step. destruct Step as [s Missing|s cell At|s out answer Read|s time Clock|
   s started events raw old Write|s started raw Request|s started raw Acquire|
   s started out answer Read|s started raw Sleep|s started raw Acquire|
   s started packet raw Unlock|s started packet events raw old Write|
   s started packet time Clock|s started finished packet events raw actual Modify|
   s out pc Blocked Actual Pending Foreign Cell Thread Mutex]; split; try reflexivity.
 - exact (SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs 0 key _ _ Read).
 - exact (SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs 0 key _ _ Read).
 - change (phase out=phase (C.caller W.Value s)).
   destruct Foreign as [Same|Other].
   + unfold phase. rewrite Same. reflexivity.
   + exact (SourcePromiseRecordCallerState.foreign_phase mode fuel pins ds hash parts base gate jobs
       0 _ _ Other).
Qed.

Lemma wait_frame key a visits b :
 SourceParallelRuntimeControlledWait.Runs W.Value mode fuel pins ds hash parts base gate jobs 0 key a visits b ->
 let before := SourceParallelRuntimeControlledWait.machine W.Value a in
 let after := SourceParallelRuntimeControlledWait.machine W.Value b in
 stop after = stop before /\ phase (caller after) = phase (caller before).
Proof.
 intro Run. induction Run as [s|s mid visits out First Rest IH]; [split;reflexivity|].
 destruct (wait_step _ _ _ First) as [Stop Idle]. destruct IH as [Stop' Idle'].
 split; [exact (eq_trans Stop' Stop)|exact (eq_trans Idle' Idle)].
Qed.

Lemma record_size s : initialized s -> length (Fine.records (PS.shared s))=length ds.
Proof.
 intro Prefix.
 destruct (SourcePromiseCallerRecordHistory.record_history mode fuel pins ds hash parts base gate jobs
   s Prefix) as [events Records].
 pose proof (SourceInstallPublicationArray.length_preserved Body.Packet _ _ _ Records) as Size.
 unfold SourceInstallPublicationArray.initial in Size. rewrite repeat_length in Size. exact Size.
Qed.

(** The true take reply excludes publication's missing-record case.
    Even a foreign tick during publication cannot restart actor zero. *)
Definition Publishing key s :=
 match SourcePromisePublishCall.control s with
 | SourcePromisePublishCall.Begin =>
     nth_error (Fine.records (PS.shared (SourcePromisePublishCall.machine s))) key <> None
 | _ => phase (SourcePromisePublishCall.machine s) = idle
 end.

Lemma publish_step key packet a b :
 SourcePromisePublishCall.Step mode fuel pins ds hash parts base gate jobs 0 key packet a b ->
 Publishing key a -> Publishing key b.
Proof.
 intro Step. destruct Step as [s Missing|s cell next event q Free Ready At Call Actual Records|
   s out Foreign|s cell old Pending At Reply]; intro Prior.
 - exfalso. exact (Prior Missing).
 - reflexivity.
 - change (phase out=idle).
   destruct (SourcePromiseCallerForeign.shared mode fuel pins ds hash parts base gate jobs 0 _ _
     Foreign) as [Same|Other].
   + unfold phase. rewrite Same. exact Prior.
   + exact (eq_trans (SourcePromiseRecordCallerState.foreign_phase
       mode fuel pins ds hash parts base gate jobs 0 _ _ Other) Prior).
 - exact Prior.
Qed.

Lemma publish_idle key packet a b :
 SourcePromisePublishCall.Runs mode fuel pins ds hash parts base gate jobs 0 key packet a b ->
 Publishing key a -> Publishing key b.
Proof.
 intro Run. induction Run as [s|s mid out First Rest IH]; intro Prior; [exact Prior|].
 exact (IH (publish_step _ _ _ _ First Prior)).
Qed.

Lemma signal_phase key a b :
 SourcePromiseSignalInstruction.Runs 0 key a b ->
 phase (SourcePromiseSignalInstruction.machine b) = phase (SourcePromiseSignalInstruction.machine a).
Proof.
 intro Run. induction Run as [s|s mid out First Rest IH]; [reflexivity|].
 rewrite IH. destruct First; reflexivity.
Qed.

Definition taken origin acquired key :=
 (SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs 0 key
   (SourcePromiseRecordCall.state origin (SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
   (SourcePromiseRecordCall.state acquired
      (SourcePromiseRecordCall.Done (SourcePromiseRecordCall.Taken true)))).

Lemma installed_idle key origin claimed after packet next :
 initialized origin -> taken origin claimed key ->
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs 0 key
   claimed after packet next -> phase after=idle.
Proof.
 intros Prefix Take (computed & resolved & checked & result & good & _ & Query & _ & Resolver &
   Good & published & signalled & Publish & Signal & Release & Frame).
 destruct (SourcePromiseTakeReturned.actual mode fuel pins ds hash parts base gate jobs
   0 key origin claimed Take) as [cell [At _]].
 assert (Claimed : initialized claimed).
 { eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs 0 key _ _ Take). }
 assert (Inside : key < length ds).
 { rewrite <- (record_size _ Claimed). apply nth_error_Some. rewrite At. discriminate. }
 destruct (SourcePromiseCallerChecking.executed mode fuel pins ds hash parts base gate jobs 0 key
   origin claimed computed Prefix Take Query) as [Computed [_ [Held _]]].
 assert (Checked : initialized checked).
 { eapply SourcePromiseClaimAcquired.append; [exact Computed|].
   eapply SourcePromiseClaimAcquired.append.
   - exact (SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs
       0 key result computed resolved Resolver Held).
   - exact (SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs
       0 key result resolved checked Good). }
 assert (Present : nth_error (Fine.records (PS.shared checked)) key <> None).
 { apply nth_error_Some. rewrite (record_size _ Checked). exact Inside. }
 rewrite Frame. change (phase signalled=idle).
 exact (eq_trans (signal_phase key _ _ Signal) (publish_idle key packet _ _ Publish Present)).
Qed.

(** The private stats, optional queue deferral and counter reference
    change independently of the stop flag and the worker phase. *)
Lemma committed key origin acquired after packet :
 initialized (caller origin) -> taken (caller origin) (caller acquired) key ->
 SourceParallelRuntimeControlledCommit.Executed mode fuel pins ds hash parts base gate jobs
   0 key acquired after packet ->
 history (caller acquired) (caller after) /\ stop after=stop acquired /\ phase (caller after)=idle.
Proof.
 intros Prefix Take Commit.
 destruct (SourceParallelRuntimeControlledCommit.actual mode fuel pins ds hash parts base gate jobs
   0 key origin acquired after packet Prefix Take Commit) as [visits Trace].
 split.
 - exact (SourceParallelRuntimeMachine.callers W.Value mode fuel pins ds hash parts base gate jobs
     _ _ _ Trace).
 - destruct Commit as (installed & deferred & next & t0 & t1 & values & _ & Timed &
     [[Defer Deferred] Post] & _ & Counter).
   destruct Timed as (readout & updated & timing & stats & Read & BodyRun & Write).
   destruct BodyRun as (ts & te & begun & body & _ & Begin & [Install BodyFrame] & _ & Idle & _).
   pose proof (SourceParallelRuntimeControlledLive.frame 0 _ _ _ _ Begin) as BeginFrame.
   pose proof (SourceParallelRuntimeControlledLive.frame 0 _ _ _ _ Idle) as EndFrame.
   pose proof (SourceParallelRuntimeSelfControl.read_caller W.Value 0 _ _ _ Read) as ReadCaller.
   pose proof (SourceParallelRuntimeSelfControl.write_caller W.Value 0 _ _ _ Write) as WriteCaller.
   pose proof (SourceParallelRuntimeCounterControl.caller W.Value 0 _ _ _ _ _ Counter) as CountCaller.
   assert (At : caller begun=caller acquired).
   { rewrite BeginFrame. exact ReadCaller. }
   pose proof (installed_idle key (caller origin) (caller begun) (caller body) packet next
     Prefix ltac:(rewrite At;exact Take) Install) as BodyIdle.
   split.
   + destruct Read as [_ RFrame], Write as [_ WFrame], Counter as [_ CFrame].
     rewrite CFrame. change (stop deferred=stop acquired). rewrite Post.
     change (stop installed=stop acquired). rewrite WFrame.
     change (stop updated=stop acquired). rewrite EndFrame.
     change (stop body=stop acquired). rewrite BodyFrame.
     change (stop begun=stop acquired). rewrite BeginFrame.
     change (stop readout=stop acquired). rewrite RFrame. reflexivity.
   + unfold caller. rewrite CountCaller.
     change (phase (C.caller SourceParallelRuntimeMixedLive.Value deferred)=idle).
     rewrite Deferred.
     change (phase (C.caller W.Value installed)=idle).
     rewrite WriteCaller, EndFrame. exact BodyIdle.
Qed.

Lemma acquired key before after answer :
 initialized (caller before) -> phase (caller before)=idle ->
 SourceParallelRuntimeControlledGet.Executed mode fuel pins ds hash parts base gate jobs 0 key
   before after answer ->
 initialized (caller after) /\ stop after=stop before /\ phase (caller after)=idle.
Proof.
 intros Prefix Idle (mid & choice & [Acquire Attached] & Branch).
 assert (Mid : initialized (caller mid)).
 { eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
   exact (SourcePromiseAcquirePrelude.actual mode fuel pins ds hash parts base gate jobs
     0 key _ _ Acquire). }
 assert (Stop : stop mid=stop before) by (rewrite Attached;reflexivity).
 assert (Phase : phase (caller mid)=idle) by (exact (eq_trans (acquire_phase key _ _ Acquire) Idle)).
 destruct choice as [packet| |].
 - destruct Branch as [Same _]. subst after. exact (conj Mid (conj Stop Phase)).
 - destruct Branch as (packet & Commit & _).
   pose proof (SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs
     0 key _ _ _ Acquire) as Selected.
   cbn [SourcePromiseAcquirePrelude.History SourcePromiseAcquirePrelude.control
     SourcePromiseAcquirePrelude.machine] in Selected.
   destruct Selected as (observed & Read & Take).
   set (origin := C.scheduled W.Value before observed).
   assert (Origin : initialized (caller origin)).
   { eapply SourcePromiseClaimAcquired.append; [exact Prefix|].
     exact (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs
       0 key _ _ Read). }
   destruct (committed key origin mid after packet Origin Take Commit) as [Run [Same Done]].
   split; [eapply SourcePromiseClaimAcquired.append; [exact Mid|exact Run]|].
   exact (conj (eq_trans Same Stop) Done).
 - destruct Branch as [waiting Wait].
   destruct (wait_frame key _ _ _ Wait) as [Same Done].
   destruct (SourceParallelRuntimeControlledWait.actual W.Value mode fuel pins ds hash parts
     base gate jobs 0 key _ _ _ Wait) as [visits [Run _]].
   split.
   + eapply SourcePromiseClaimAcquired.append; [exact Mid|].
     exact (SourceParallelRuntimeMachine.callers W.Value mode fuel pins ds hash parts base gate
       jobs _ _ _ Run).
   + exact (conj (eq_trans Same Stop) (eq_trans Done Phase)).
Qed.

Theorem loop_frame stride total t0 program before trace after calls outcome :
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate jobs 0 stride
   total t0 program before trace after calls outcome ->
 initialized (caller before) -> phase (caller before)=idle ->
 initialized (caller after) /\ stop after=stop before /\ phase (caller after)=idle.
Proof.
 intro Run. induction Run as [s result|key next before mid trace after answer calls result Get Rest IH|
   position d next before prefix mid suffix after calls result Report Rest IH|
   position d next before trace after error Report]; intros Prefix Idle.
 - exact (conj Prefix (conj eq_refl Idle)).
 - destruct (acquired key before mid answer Prefix Idle Get) as [Init [Same Ready]].
   destruct (IH Init Ready) as [Final [Stop Done]].
   exact (conj Final (conj (eq_trans Stop Same) Done)).
 - destruct (SourceParallelWorkerStopCaller.heartbeat_frame _ _ _ _ _ _ _ _ _ _ _ Report)
     as [Called Same].
   change (caller mid=caller before) in Called.
   destruct (IH ltac:(rewrite Called;exact Prefix) ltac:(rewrite Called;exact Idle))
     as [Final [Stop Done]].
   exact (conj Final (conj (eq_trans Stop Same) Done)).
 - destruct (SourceParallelWorkerStopCaller.heartbeat_frame _ _ _ _ _ _ _ _ _ _ _ Report)
     as [Called Same].
   change (caller after=caller before) in Called. rewrite Called.
   exact (conj Prefix (conj Same Idle)).
Qed.

Lemma slots_ready s :
 initialized (caller s) -> phase (caller s)=idle ->
 AH.Good D.Slot (slots s) /\ Forall (SourcePromiseResolverProgress.Available D.Slot 0) (slots s).
Proof.
 intros Prefix Idle. split.
 - exact (SourcePromiseCallerPromiseHistory.initialized mode fuel pins ds hash parts base gate
     jobs _ Prefix).
 - destruct (PS.actual mode fuel pins ds hash parts base gate jobs _ _ Prefix)
     as [visits Claimed].
   pose proof (proj1 (SourcePromiseClaimedScheduler.history mode fuel pins ds hash parts base
     gate jobs _ _ _ Claimed)) as Trace.
   pose proof (SourcePromiseSchedulerAvailability.initialized mode fuel pins ds hash parts
     base gate jobs _ _ Trace 0) as Safe.
   change (SourcePromisePhaseAvailability.Safe 0 (slots s) (phase (caller s))) in Safe.
   rewrite Idle in Safe. exact (SourcePromisePhaseAvailability.idle 0 _ Safe).
Qed.
End Program.

(** Invoke the swap first. Any worker currently holding the stop cell
    completes its Get between the invoke and exchange, as required by
    the ticks in the older mixed control. The actor comes from the
    authoritative task table. *)
Definition pending_ref s := P.update (SS.ref s) 0 (P.WaitingSwap true).
Definition pending_stop s := SS.stopped s (pending_ref s) SS.SetPending.

Lemma finish_reader s old :
 SourceParallelRefinedStopWorkerFrames.Workers (SS.view s) ->
 SourceTypedRefGetCall.Available bool unit 0 (SS.ref s) ->
 P.Good old (SS.ref s) ->
 exists prefix ready, length prefix <= 2 /\
 SourceTypedRefTickRuns.Runs bool unit (pending_ref s) prefix ready /\
 SS.Runs (pending_stop s) (map fst prefix) (SS.stopped s ready SS.SetPending) /\
 P.cell ready=Some old /\ P.threads ready 0=P.WaitingSwap true.
Proof.
 intros Workers Available Good.
 assert (Waiting : P.threads (pending_ref s) 0=P.WaitingSwap true).
 { unfold pending_ref,P.update. cbn [P.threads]. apply P.same. }
 unfold P.Good in Good. revert Good.
 destruct (P.cell (SS.ref s)) as [value|] eqn:Cell; intro Good.
 - destruct Good as [Equal _]. subst value. exists [],(pending_ref s).
   split; [repeat constructor|split; [constructor|split; [constructor|split; [exact Cell|exact Waiting]]]].
 - destruct Good as [actor [Own _]].
   destruct (SourceParallelWorkerStopOpen.holder s actor old Workers Available Own)
     as (t & flag & Nonzero & Task & Pending & Held).
   assert (Now : P.threads (pending_ref s) actor=P.HeldGet old flag).
   { unfold pending_ref,P.update. cbn [P.threads]. rewrite P.other by exact Nonzero. exact Held. }
   assert (Other : 0<>actor) by (intro Equal; apply Nonzero; symmetry; exact Equal).
   destruct flag.
   + set (out := P.mkState (Some old) (P.replace (P.threads (pending_ref s))
       actor (P.Returned (inl old)))).
     exists [(actor,@P.Read bool unit actor old)],out. split; [repeat constructor|split].
     * eapply SourceTypedRefTickRuns.more with (mid:=out).
       -- unfold P.tick. rewrite Now. reflexivity.
       -- constructor.
     * split.
       -- eapply SS.more; [exact (SourceParallelWorkerStopOpen.release
            (pending_stop s) actor t old Nonzero Task Pending Now)|constructor].
       -- split; [reflexivity|]. unfold out. cbn [P.threads]. rewrite P.other by exact Other.
          exact Waiting.
   + set (mid := P.update (pending_ref s) actor (P.HeldGet old true)).
     assert (Copied : P.threads mid actor=P.HeldGet old true).
     { unfold mid,P.update. cbn [P.threads]. apply P.same. }
     set (out := P.mkState (Some old) (P.replace (P.threads mid) actor (P.Returned (inl old)))).
     exists [(actor,@P.Silent bool unit);(actor,@P.Read bool unit actor old)],out.
     split; [repeat constructor|split].
     * eapply SourceTypedRefTickRuns.more with (mid:=mid).
       -- unfold P.tick. rewrite Now. reflexivity.
       -- eapply SourceTypedRefTickRuns.more with (mid:=out).
          ++ unfold P.tick. rewrite Copied. reflexivity.
          ++ constructor.
     * split.
       -- eapply SS.more; [exact (SourceParallelWorkerStopOpen.duplicate
            (pending_stop s) actor t old Nonzero Task Pending Now)|].
          eapply SS.more; [exact (SourceParallelWorkerStopOpen.release
            (SourceParallelWorkerStopOpen.copied (pending_stop s) actor old) actor t old
            Nonzero Task Pending Copied)|constructor].
       -- split; [reflexivity|]. unfold out. cbn [P.threads]. rewrite P.other by exact Other.
          unfold mid,P.update. cbn [P.threads]. rewrite P.other by exact Other. exact Waiting.
Qed.

Lemma flag_steps s old :
 SS.pc s=SS.SetBegin ->
 SourceParallelRefinedStopWorkerFrames.Workers (SS.view s) ->
 SourceTypedRefGetCall.Available bool unit 0 (SS.ref s) ->
 P.Good old (SS.ref s) ->
 exists actors raw, length actors <= 4 /\
 SS.Runs s actors (SS.stopped s raw SS.LockBegin) /\
 SourceParallelRuntimeControlledStopFlag.Call W.Value 0 (SS.common s)
   (SS.common (SS.stopped s raw SS.LockBegin)) /\
 P.Good true raw.
Proof.
 intros At Workers Available Good.
 destruct (finish_reader s old Workers Available Good)
   as (prefix & ready & Bound & Ticks & Run & Full & Waiting).
 assert (Invoke : SourceTypedRefHistory.invoke bool unit 0 (SourceTypedRefHistory.Swap true)
   (SS.ref s)=Some (pending_ref s)).
 { unfold SourceTypedRefHistory.invoke. destruct Available as [Idle|[answer Reply]].
   - rewrite Idle. reflexivity.
   - rewrite Reply. reflexivity. }
 set (raw := P.mkState (Some true) (P.replace (P.threads ready) 0 (P.Returned (inl old)))).
 assert (Exchange : P.tick 0 ready=Some (raw,P.Swapped 0 old true)).
 { unfold P.tick. rewrite Waiting,Full. reflexivity. }
 assert (Call : SourceTypedRefSwapFinishControl.Call bool unit 0 true (SS.ref s)
   (prefix++[(0,P.Swapped 0 old true)]) raw old).
 { exists (pending_ref s),ready,prefix. split; [exact Invoke|split; [exact Ticks|]].
   exact (conj Waiting (conj Exchange eq_refl)). }
 exists (0::(map fst prefix++[0])),raw. split.
 - cbn [length]. rewrite app_length,map_length.
   exact (proj1 (Nat.succ_le_mono _ _) (Nat.add_le_mono _ _ _ _ Bound (Nat.le_refl 1))).
 - split.
   + eapply SS.more with (mid:=pending_stop s).
     * apply SS.invoke_set with (raw:=pending_ref s); [exact At|exact Invoke].
     * eapply append; [exact Run|]. eapply SS.more.
       -- eapply SS.exchanged_set with (raw:=raw) (old:=old); [reflexivity|exact Exchange].
       -- constructor.
   + split.
     * split; [eexists;exists old;exact Call|reflexivity].
     * destruct (SourceTypedRefHistory.trace bool unit old _ _ _
         (SourceTypedRefSwapFinishControl.actual bool unit 0 true _ _ _ _ Call) Good)
         as [last [_ Last]].
       assert (Same : true=last).
       { unfold P.Good in Last. exact (proj1 Last). }
       rewrite Same. exact Last.
Qed.

Lemma notify_steps s :
 SS.pc s=SS.LockBegin -> P.Good true (SS.ref s) -> Uncontended (SS.common s) ->
 exists out, SS.Runs s [0;0;0;0] out /\ SS.pc out=SS.Next /\
 SourceParallelRuntimeControlledStopNotify.Call W.Value 0 (SS.common s) (SS.common out) /\
 Awake (SS.view out).
Proof.
 intros At Good [[answer Actor] [Free Owner]].
 set (request := M.local (SS.mutex s) 0 M.Acquiring).
 set (claimed := M.claim request 0).
 set (released := M.leave claimed 0 M.Released).
 assert (Request : M.begin 0 (SS.mutex s)=Some request).
 { change (M.threads (SS.mutex s) 0=M.Idle \/ M.threads (SS.mutex s) 0=M.Released) in Free.
   unfold M.begin. destruct Free as [Idle|Done]; [rewrite Idle|rewrite Done]; reflexivity. }
 assert (Acquire : M.acquire 0 request=Some claimed).
 { change (M.owner request=None) in Owner. unfold M.acquire. rewrite Owner. reflexivity. }
 set (a:=SS.mutexed s request SS.LockPending).
 set (b:=SS.mutexed a claimed SS.Unlock).
 set (c:=SS.mutexed b released SS.NotifyAll).
 exists (SS.notified c). split.
 - eapply SS.more with (mid:=a); [apply SS.request with (raw:=request); [exact At|exact Request]|].
   eapply SS.more with (mid:=b); [apply SS.acquire with (raw:=claimed); [reflexivity|exact Acquire]|].
   eapply SS.more with (mid:=c); [apply SS.unlock with (raw:=released); reflexivity|].
   eapply SS.more; [apply SS.notify_all;reflexivity|constructor].
 - split; [reflexivity|split].
   + exists (SS.queue (SS.notified c)). split; [|reflexivity].
     exists answer. split; [exact Actor|]. unfold SourceSchedulerControlledStopNotify.run.
     change (M.begin 0 (SourceSchedulerControlledStopNotify.mutex Body.Packet
       (SourcePromiseCallerPhysical.scheduler (C.caller W.Value (SS.common s))))=Some request)
       in Request.
     rewrite Request,Acquire. reflexivity.
   + split; [exact Good|split].
     * exact (all_physical_awake released).
     * exact (all_tasks_awake (SS.view c)).
Qed.

Theorem shared_shutdown s old :
 SS.pc s=SS.SetBegin ->
 SourceParallelRefinedStopWorkerFrames.Workers (SS.view s) ->
 SourceTypedRefGetCall.Available bool unit 0 (SS.ref s) ->
 P.Good old (SS.ref s) -> Uncontended (SS.common s) ->
 AH.Good D.Slot (slots (SS.common s)) ->
 Forall (SourcePromiseResolverProgress.Available D.Slot 0) (slots (SS.common s)) ->
 exists actors mid out,
   length actors<=8 /\ SS.Runs s actors mid /\
   SS.site mid=SS.site s /\ SS.resolveAll mid=SS.resolveAll s /\
   SourceParallelRuntimeControlledStopSync.Executed W.Value 0 (SS.common s) (SS.common mid) /\
   Cleanup mid out /\ Effects mid out.
Proof.
 intros At Workers Main Good Free Slots Available.
 destruct (flag_steps s old At Workers Main Good) as (first & raw & Bound & Run & Flag & Written).
 destruct (notify_steps (SS.stopped s raw SS.LockBegin) eq_refl Written Free)
   as (mid & Notify & Next & Call & Safe).
 pose proof (append _ _ _ Run _ _ Notify) as All.
 destruct (suffix_frame _ _ _ All) as [Tag [Site Same]].
 assert (Sync : SourceParallelRuntimeControlledStopSync.Executed W.Value 0
   (SS.common s) (SS.common mid)).
 { exists (SS.common (SS.stopped s raw SS.LockBegin)). split; assumption. }
 rewrite <- Same in Slots,Available.
 assert (Walk : exists out, Cleanup mid out).
 { unfold Cleanup. destruct (SS.resolveAll mid).
   - pose proof (proj1 (SourceParallelRuntimeControlledStopSync.stopped W.Value 0 _ _ Sync))
       as Full.
     destruct (CW.complete W.Value 0 (SS.common mid) Full Slots Available) as [out [Calls _]].
     exists out. exact (conj Next (conj Full Calls)).
   - exists (SS.common mid). exact (conj Next eq_refl). }
 destruct Walk as [out Executed]. exists (first++[0;0;0;0]),mid,out.
 split; [rewrite app_length;exact (Nat.add_le_mono _ _ _ _ Bound (Nat.le_refl 4))|].
 split; [exact All|split; [exact Site|split; [exact Tag|split; [exact Sync|]]]].
 exact (conj Executed (effects _ _ Executed Safe Slots)).
Qed.

Section History.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (stride total:nat) (times:SourceParallelPostCommitIO.Times)
 (programs:nat->SourceLiveCommands.Program W.Value)
 (prior:list nat) (old:W.State) (tStart:nat) (tasks:list nat).
Hypothesis Prefix : W.Runs ds hash base gate jobs sharedId noMark
 (W.initial ds hash base gate jobs stride programs) prior old.
Hypothesis Phase : W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart tasks.

Local Notation start := (SourceParallelInstallSpawnPrefix.countersNew (W.common old)).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
  (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
  base gate jobs 0 stride total (SourceParallelPostCommitIO.t0 times) program start).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
  base gate jobs 0 stride total (SourceParallelPostCommitIO.t0 times)).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs stride tStart tasks program).
Local Notation mixed := (SourceParallelRuntimeStopControlCleanup.Run W.Value ds hash base gate jobs).

Lemma claim_phase before actors after :
 W.Runs ds hash base gate jobs sharedId noMark before actors after ->
 phase (W.caller after)=phase (W.caller before).
Proof.
 intro Run. induction Run as [s|s actor mid actors out First Rest IH]; [reflexivity|].
 rewrite IH. destruct First; reflexivity.
Qed.

Definition Reached committed cleanup site out :=
 exists ticks written,
 SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   (SourceParallelInstallSpawnPrefix.state (W.common old) (W.origins old)
     (W.drainRef old) (W.mainPC old))
   [SourceParallelInstallSpawnPrefix.DrainStored tasks ticks;
    SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.state start (W.origins old) written
     (SourceParallelInstallSpawnPrefix.CommitReady tStart tasks)) /\
 let s := SourceParallelWorkerStopCaller.incoming (R.embed old) tStart tasks written
   committed cleanup site in
 exists actors mid, length actors<=8 /\ SS.Runs s actors mid /\
   SS.site mid=site /\ SS.resolveAll mid=cleanup /\
   SourceParallelRuntimeControlledStopSync.Executed W.Value 0 committed (SS.common mid) /\
   Cleanup mid out /\ Effects mid out /\
   (forall default key value, AH.Read D.Slot default (slots committed) key value ->
      AH.Read D.Slot default (slots out) key value) /\
   (cleanup=true -> Readable out).

Theorem reached trace committed calls outcome cleanup site :
 loop trace committed calls outcome -> Uncontended committed ->
 exists out, Reached committed cleanup site out /\ mixed cleanup 0 committed out.
Proof.
 intros Loop Free.
 assert (Drain : W.drainRef old=P.initial (SourceParallelTaskEffects.Return tt)).
 { rewrite (SourceParallelWorkerStopCaller.claim_drain _ _ _ _ _ _ _ _ _ _ Prefix). reflexivity. }
 destruct (SourceParallelTaskRegistration.drain_registration 0 tasks
   (SourceParallelTaskEffects.Return tt) (W.drainRef old)
   ltac:(rewrite Drain;apply P.initial_good) ltac:(rewrite Drain;left;reflexivity))
   as (ticks & written & previous & getEvents & read & Stored & _).
 pose proof (W.caller_history mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ Prefix) as Before.
 destruct (loop_frame mode fuel pins ds hash parts base gate jobs _ _ _ _ _ _ _ _ _
   Loop Before (claim_phase _ _ _ Prefix)) as [After [Same Idle]].
 change (stop committed=stop (W.common old)) in Same.
 destruct (slots_ready mode fuel pins ds hash parts base gate jobs _ After Idle) as [Good Can].
 set (s:=SourceParallelWorkerStopCaller.incoming (R.embed old) tStart tasks written
   committed cleanup site).
 destruct (SI.initialized_entry_fit mode fuel pins ds hash parts base gate jobs sharedId noMark
   stride programs prior old [] (R.embed old) cleanup site Prefix (R.done _))
   as [_ [Workers [Available StopValue]]].
 unfold SS.StopValue in StopValue. destruct StopValue as [[v Valid] _].
 assert (Classified : SourceParallelRefinedStopWorkerFrames.Workers (SS.view s)).
 { intros actor Different.
   change (S.Required (S.busy (R.tasks (R.embed old)) actor) (stop committed) actor).
   rewrite Same. exact (Workers actor Different). }
 assert (Main : SourceTypedRefGetCall.Available bool unit 0 (stop committed)).
 { rewrite Same. exact Available. }
 assert (Cell : P.Good v (stop committed)) by (rewrite Same;exact Valid).
 destruct (shared_shutdown s v eq_refl Classified Main Cell Free Good Can)
   as (actors & mid & out & Bound & Run & Site & Tag & Sync & CleanupRun & Safe).
 change (SS.resolveAll mid=cleanup) in Tag.
 exists out. split.
 - exists ticks,written. split.
   + rewrite Phase. eapply SourceParallelInstallSpawnPrefix.more.
     * eapply SourceParallelInstallSpawnPrefix.register. exact Stored.
     * eapply SourceParallelInstallSpawnPrefix.more;
         [apply SourceParallelInstallSpawnPrefix.allocate|constructor].
   + exists actors,mid. split; [exact Bound|split; [exact Run|split; [exact Site|]]].
     split; [exact Tag|split; [exact Sync|split; [exact CleanupRun|split; [exact Safe|]]]].
     destruct Safe as [_ [_ [_ [_ [Keeps [Full _]]]]]].
     split.
     * intros default key value Earlier. apply (Keeps default key value).
       rewrite (proj2 (proj2 (suffix_frame _ _ _ Run))). exact Earlier.
     * intro All. exact (proj2 (Full (eq_trans Tag All))).
 - apply SourceParallelRuntimeStopControlCleanup.existing.
   exists (SS.common mid). split; [exact Sync|].
   destruct CleanupRun as [_ Branch]. rewrite Tag in Branch.
   destruct cleanup; [exact (proj2 Branch)|exact Branch].
Qed.

(** The same runtime is used at WorkersStopped and in the worker suffix.
    On a quiet diagnostic path the entire normal execution ends at Return. *)
Theorem normal_quiet trace committed calls result report value tEnd tE tF :
 stride=0 -> loop trace committed calls (Normal result) -> Uncontended committed ->
 P.Good value report ->
 SourceTypedRefGetCall.Available SourceParallelTaskRegistration.Report unit 0 report ->
 exists ticks written previous out,
 SourceParallelTaskRegistration.setReport 0 jobs tStart tEnd tasks report ticks written previous /\
 Reached committed (SourceParallelPostCommitControl.resolveAll result) SS.NormalStop out /\
 post whole start report
   [SourceParallelPostCommitProgram.External trace;
    SourceParallelPostCommitProgram.External [Response MonoNanos (inr tEnd)];
    SourceParallelPostCommitProgram.External [Response MonoMs (inr tE)];
    SourceParallelPostCommitProgram.ReportStored
      (SourceParallelTaskReport.report jobs tStart tEnd tasks) ticks;
    SourceParallelPostCommitProgram.WorkersStopped (SourceParallelPostCommitControl.resolveAll result);
    SourceParallelPostCommitProgram.External [Response MonoMs (inr tF)]]
   out written calls (Normal (SourceDiagnosticParallelCommit.public result)).
Proof.
 intros Quiet Loop Free Good Available.
 destruct (reached trace committed calls _ (SourceParallelPostCommitControl.resolveAll result)
   SS.NormalStop Loop Free) as [out [Worker Stopped]].
 destruct (SourceParallelTaskRegistration.report_registration 0 jobs tStart tEnd tasks
   value report Good Available) as (ticks & written & previous & getEvents & read & Stored & _).
 exists ticks,written,previous,out. split; [exact Stored|split; [exact Worker|]].
 rewrite <- (app_nil_r calls).
 eapply SourceParallelPostCommitProgram.committed with
   (calls:=calls) (tail:=[]) (mid:=committed) (result:=result).
 - apply SourceParallelCommitCatchProgram.normal. exact Loop.
 - apply SourceParallelPostCommitProgram.nanos.
   apply SourceParallelPostCommitProgram.millis.
   eapply SourceParallelPostCommitProgram.registered with (written:=written) (old:=previous).
   + exact Stored.
   + eapply SourceParallelPostCommitProgram.stopped; [exact Stopped|].
     apply SourceParallelPostCommitProgram.millis.
     rewrite Quiet. apply SourceParallelPostCommitProgram.returned.
Qed.

Theorem exceptional trace failed calls error :
 loop trace failed calls (Fault error) -> Uncontended failed ->
 exists out, Reached failed true SS.ExceptionalStop out /\
   forall report, post whole start report [SourceParallelPostCommitProgram.External trace]
     out report calls (Fault error).
Proof.
 intros Loop Free.
 destruct (reached trace failed calls _ true SS.ExceptionalStop Loop Free)
   as [out [Worker Stopped]].
 exists out. split; [exact Worker|]. intro report.
 apply SourceParallelPostCommitProgram.commit_failed.
 eapply SourceParallelCommitCatchProgram.caught; [exact Loop|exact Stopped].
Qed.
End History.
End SourceParallelWorkerStopAcquired.
Print Assumptions SourceParallelWorkerStopAcquired.loop_frame.
Print Assumptions SourceParallelWorkerStopAcquired.shared_shutdown.
Print Assumptions SourceParallelWorkerStopAcquired.reached.
Print Assumptions SourceParallelWorkerStopAcquired.normal_quiet.
Print Assumptions SourceParallelWorkerStopAcquired.exceptional.

