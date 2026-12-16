(** Shutdown may leave several tasks at InstallBoundary. Lift a sequence of
    controlled caller-side installers to installTimed calls on the very same
    common runtime. Their order need not be the order in which Main waits.
    Each installation consumes a valid held claim and returns no retained
    key. The proof uses ownership instead of requiring a still-empty promise
    after cleanup. A concrete cleanup-first schedule is instantiated below. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelWorkerRegisteredHistory SourceParallelWorkerControlProjection
 SourceParallelWorkerClaimMachine SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerStopCaller SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopDrain
 SourceParallelWorkerStopReachable SourceParallelWorkerTaskStore
 SourceParallelInstallTiming SourceParallelInstallBody SourceParallelInstallSpawnPrefix
 SourceParallelStoredTaskEffects SourceParallelTaskRegistration SourceParallelTaskReport
 SourceParallelTaskEffects SourceParallelCallerMachine SourceParallelRuntimeMachine
 SourceParallelRuntimeAppend SourceParallelRuntimeControlledTiming
 SourceParallelRuntimeControlledReport SourceParallelRuntimeLiveControl
 SourceParallelRuntimeCleanupTrace SourceParallelWorkerStopRaceCatch
 SourceParallelRuntimeControlledLive SourceParallelRuntimeMixedLive
 SourceParallelRuntimeTimedLive SourceParallelRuntimeLiveProgress
 SourceParallelRefinedStopInvariant SourceSchedulerWorkerControl SourceSchedulerWorkerTrace
 SourcePromiseInstallerControlled SourcePromiseInstallerControlledTail
 SourcePromiseClaimedInterleave SourcePromiseClaimedPhase SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseCallerScheduler SourcePromiseCallerChecking
 SourcePromiseClaimAcquired SourcePromiseResolverControl SourcePromiseCallerGoodB
 SourceLiveCommands SourceLiveMachine SourceLiveCommandHistory SourceLiveProgramBounds
 SourceTypedRefProtocol SourceTypedRefTickRuns SourceTypedRefGetCall
 SourceParallelSelectedClaim SourceParallelSelectedResolve SourceParallelSelectedRelease
 SourceParallelSelectedStopped SourceParallelSelectedTiming.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerInstallDrain.
Local Notation stats := SourceStats.WStats.
Local Notation idle := (SourceLiveMachine.Running SourceParallelWorkerClaimMachine.Value (SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done)).
Local Notation live := (SourceParallelCallerMachine.live SourceParallelWorkerClaimMachine.Value).
Local Notation caller := (SourceParallelCallerMachine.caller SourceParallelWorkerClaimMachine.Value).
Local Notation stop := (SourceParallelCallerMachine.stop SourceParallelWorkerClaimMachine.Value).
Local Notation attach := (SourceParallelRuntimeLiveProgress.attached SourceParallelWorkerClaimMachine.Value).
Local Notation enabled := SourceParallelRuntimeTimedLive.enabled.

Inductive Action:=
 |Unchanged (atBoundary:SourceParallelWorkerRegisteredHistory.Position)
 |Install (old:stats) (cont:option nat) (lo hi key ts te:nat)
    (packet:SourceParallelInstallBody.Packet).

Definition start a:=match a with
 |Unchanged p=>SourceParallelWorkerRegisteredHistory.boundary p
 |Install old cont lo hi key _ _ _=>SourceParallelWorkerRefinedFoundation.Legacy (SourceParallelWorkerClaimMachine.InstallBoundary old cont lo hi key)
 end.
Definition point a:=match a with
 |Unchanged p=>p
 |Install old _ lo hi key ts te _=>SourceParallelWorkerRegisteredHistory.position true (SourceStats.add old key ts te) lo hi
 end.
Definition extra a:list SourceParallelWorkerControlProjection.Event:=match a with
 |Unchanged _=>[]
 |Install old _ _ _ key ts te _=>[SourceSchedulerWorkerControl.Installed stats None (SourceStats.add old key ts te)]
 end.
Definition points (actions:nat->Action) i:=point (actions i).

Lemma extend (ds:list Declaration) a :
 SourceSchedulerWorkerTrace.Runs stats (length ds) (SourceParallelWorkerControlProjection.control (length ds) (start a)) (extra a++SourceParallelWorkerRegisteredHistory.finish (point a))
   (SourceParallelWorkerTaskStore.control (SourceParallelWorkerRegisteredHistory.returned (point a))).
Proof.
 destruct a as [p|old cont lo hi key ts te packet].
 - exact (SourceParallelWorkerRegisteredHistory.finish_control ds p).
 - cbn [extra app]. eapply SourceSchedulerWorkerTrace.more;[|exact (SourceParallelWorkerRegisteredHistory.finish_control ds (point
     (Install old cont lo hi key ts te packet)))]. reflexivity.
Qed.

Lemma inactive a : SourceParallelRefinedStopInvariant.pending (start a)=false.
Proof. destruct a as [[flag old lo hi]|old cont lo hi key ts te packet];[destruct flag|];reflexivity. Qed.

Definition Idle s:=forall i,SourceLiveMachine.actors SourceParallelWorkerClaimMachine.Value (live s) (Datatypes.S i)=idle.

(** With all worker live programs at Return, activating a single worker
    cannot change any other worker's residual program. *)
Lemma remain_idle owner program before after value actor :
 SourceParallelRuntimeLiveControl.Call SourceParallelWorkerClaimMachine.Value owner program before after value ->
 actor<>owner -> SourceLiveMachine.actors SourceParallelWorkerClaimMachine.Value (live before) actor=idle ->
 SourceLiveMachine.actors SourceParallelWorkerClaimMachine.Value (live after) actor=idle.
Proof.
 intros (previous & visits & At & Run & Frame & Returned) Different Ready.
 destruct (SourceLiveCommandHistory.history SourceParallelWorkerClaimMachine.Value _ _ _ Run actor) as [events History].
 unfold SourceParallelRuntimeMachine.entered in History. cbn [SourceParallelCallerMachine.live] in History.
 rewrite SourceLiveCommandHistory.local_other in History by exact Different.
 rewrite Ready in History. pose proof (SourceParallelSelectedTiming.no_more events _ History) as Same.
 change (SourceLiveCommandHistory.erase SourceParallelWorkerClaimMachine.Value (SourceLiveMachine.actors SourceParallelWorkerClaimMachine.Value (live after) actor)=SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done) in Same.
 destruct (SourceLiveMachine.actors SourceParallelWorkerClaimMachine.Value (live after) actor)
   as [code|f k next|f k next|f k n next];
   cbn [SourceLiveCommandHistory.erase] in Same;try discriminate. rewrite Same. reflexivity.
Qed.

Lemma guarded_idle i active program before after :
 Idle before -> SourceParallelRuntimeControlledLive.Guarded (Datatypes.S i) active program before after -> Idle after.
Proof.
 unfold SourceParallelRuntimeControlledLive.Guarded. destruct active.
 - intros Ready Run j. destruct (Nat.eq_dec j i) as [->|Different].
   + destruct Run as (previous & visits & At & Path & Frame & Returned). exact Returned.
   + eapply remain_idle;[exact Run|congruence|exact (Ready j)].
 - intros Ready Same. rewrite Same. exact Ready.
Qed.

Lemma reattach i active program before after current :
 live current=live before -> SourceParallelRuntimeControlledLive.Guarded i active program before after ->
 SourceParallelRuntimeControlledLive.Guarded i active program current (attach current (live after)).
Proof.
 unfold SourceParallelRuntimeControlledLive.Guarded. destruct active.
 - intros Same (previous & visits & At & Run & Frame & Returned).
   change (SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value current=SourceParallelCallerMachine.live SourceParallelRuntimeMixedLive.Value before) in Same.
   exists previous,visits. split;[rewrite Same;exact At|split].
   + unfold SourceParallelRuntimeMachine.entered. cbn [SourceParallelCallerMachine.live]. rewrite Same. exact Run.
   + split;[reflexivity|exact Returned].
 - intros Same Equal. subst after. rewrite <-Same.
   apply SourceParallelRuntimeLiveProgress.attached_same.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat).
Local Notation run := (SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation body := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs).
Local Notation timed := (SourceParallelRuntimeControlledTiming.Executed mode fuel pins ds hash parts base gate jobs).
Local Notation trace := (SourceParallelRuntimeMachine.Trace SourceParallelWorkerClaimMachine.Value mode fuel pins ds hash parts base gate jobs).
Local Notation join := (SourceParallelRuntimeAppend.append SourceParallelWorkerClaimMachine.Value mode fuel pins ds hash parts base gate jobs).
Local Notation guarded := (SourceParallelRuntimeControlledLive.complete mode fuel pins ds hash parts base gate jobs).
Local Notation actual := (SourceParallelRuntimeControlledLive.actual mode fuel pins ds hash parts base gate jobs).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation history := (SourceParallelWorkerRegisteredHistory.History mode fuel pins ds hash parts base gate jobs sharedId true).

Definition LiveReady current:=exists stride programs previous visits,
 trace (SourceParallelCallerMachine.initial SourceParallelWorkerClaimMachine.Value ds hash base gate jobs stride programs) visits previous /\
 live current=live previous /\ Idle previous.

(** Extract an actual caller history directly from ownership and the
    installer controls. Cleanup may already have resolved this promise. *)
Lemma caller_run owner key before after packet :
 SourcePromiseForeignScheduler.Valid (SourcePromiseCallerScheduler.shared before) ->
 SourcePromiseClaimedPhase.Owns (SourcePromiseFineSchedulerExecution.records (SourcePromiseCallerScheduler.shared before)) owner key ->
 body owner key before after packet None -> run before after.
Proof.
 intros Valid Held (computed & resolved & checked & result & good &
   Packet & Check & Phase & Resolve & Read & Tail).
 destruct (SourcePromiseCallerChecking.projected mode fuel pins ds hash parts base gate jobs
   owner key _ _ Check Valid Held) as [First Interleave].
 destruct (SourcePromiseClaimedInterleave.history mode fuel pins ds hash parts base gate jobs
   owner key _ _ Interleave Valid Held) as [_ [Ticket _]].
 eapply SourcePromiseClaimAcquired.append;[exact First|].
 eapply SourcePromiseClaimAcquired.append.
 - exact (SourcePromiseResolverControl.actual mode fuel pins ds hash parts base gate jobs
     owner key result _ _ Resolve Ticket).
 - eapply SourcePromiseClaimAcquired.append.
   + exact (SourcePromiseCallerGoodB.actual mode fuel pins ds hash parts base gate jobs
       owner key result _ _ Read).
   + exact (SourcePromiseInstallerControlledTail.actual mode fuel pins ds hash parts base gate jobs
       owner key packet _ _ _ Tail).
Qed.

(** Input describes only the caller. It supplies neither a runtime
    trace nor the two live writes nor a workerLoop transition. *)
Definition Work i a before after:=match a with
 |Unchanged _=>after=before
 |Install _ _ _ _ key _ _ packet=>
   SourcePromiseForeignScheduler.Valid (SourcePromiseCallerScheduler.shared before) /\
   SourcePromiseClaimedPhase.Owns (SourcePromiseFineSchedulerExecution.records (SourcePromiseCallerScheduler.shared before)) (Datatypes.S i) key /\
   body (Datatypes.S i) key before after packet None
 end.
Definition Call i a before after:=match a with
 |Unchanged _=>after=before
 |Install old _ _ _ key ts te packet=>
   timed (Datatypes.S i) i key before old after (SourceStats.add old key ts te) packet None
 end.

Lemma lift_one i a before target :
 LiveReady before -> Work i a (caller before) target ->
 exists after visits, Call i a before after /\ trace before visits after /\
 caller after=target /\ stop after=stop before /\ LiveReady after.
Proof.
 destruct a as [p|old cont lo hi key ts te packet].
 - intros Ready Same. exists before,[before].
   split;[reflexivity|split;[constructor|exact (conj (eq_sym Same) (conj eq_refl Ready))]].
 - intros (stride & programs & prev & visits & Prefix & Same & Ready)
     (Valid & Held & Executed).
   pose proof (caller_run _ _ _ _ _ Valid Held Executed) as Path.
   destruct (guarded (Datatypes.S i) (enabled before) (SourceLiveCommands.begin i key ts)
     stride programs visits prev SourceParallelRuntimeMixedLive.Done Prefix (Ready i)
     (SourceLiveProgramBounds.begin _ _ i key ts)) as (first & Begin & _).
   pose proof (guarded_idle _ _ _ _ _ Ready Begin) as ReadyNow.
   destruct (actual _ _ _ _ _ Begin) as [startVisits Start].
   destruct (join _ _ _ Prefix _ _ Start) as (started & Began & _).
   destruct (guarded (Datatypes.S i) (enabled before) (SourceLiveCommands.idle i) stride programs
     started first SourceParallelRuntimeMixedLive.Done Began (ReadyNow i) (SourceLiveProgramBounds.idle _ _ i))
     as (last & Ended & _).
   pose proof (guarded_idle _ _ _ _ _ ReadyNow Ended) as ReadyLast.
   destruct (actual _ _ _ _ _ Ended) as [endVisits EndTrace].
   destruct (join _ _ _ Began _ _ EndTrace) as (finished & History & _).
   set (begun:=attach before (live first)).
   set (middle:=SourceParallelCallerMachine.scheduled SourceParallelWorkerClaimMachine.Value begun target).
   set (out:=attach middle (live last)).
   pose proof (reattach (Datatypes.S i) (enabled before) (SourceLiveCommands.begin i key ts)
     prev first before Same Begin) as BeginHere.
   pose proof (reattach (Datatypes.S i) (enabled before) (SourceLiveCommands.idle i)
     first last middle eq_refl Ended) as EndHere.
   destruct (actual _ _ _ _ _ BeginHere) as [firstVisits Earlier].
   destruct (SourceParallelCallerMachine.lift SourceParallelWorkerClaimMachine.Value mode fuel pins ds hash parts base gate jobs
     _ _ Path begun eq_refl) as [inner Body].
   pose proof (SourceParallelRuntimeMachine.included SourceParallelWorkerClaimMachine.Value mode fuel pins ds hash parts base gate jobs
     _ _ _ Body) as Middle.
   destruct (actual _ _ _ _ _ EndHere) as [lastVisits Later].
   destruct (join _ _ _ Earlier _ _ Middle) as (joined & Joined & _).
   destruct (join _ _ _ Joined _ _ Later) as (allVisits & All & _).
   exists out,allVisits. split.
   + exists ts,te,begun,middle.
     split;[apply SourceParallelInstallTiming.clock_reply|split;[exact BeginHere|]].
     split;[split;[exact Executed|reflexivity]|split].
     * apply SourceParallelInstallTiming.clock_reply.
     * exact (conj EndHere eq_refl).
   + split;[exact All|split;[reflexivity|split;[reflexivity|]]].
     exists stride,programs,last,finished. exact (conj History (conj eq_refl ReadyLast)).
Qed.

Section Actions.
Variable actions:nat->Action.
Definition atLane i:=points actions i.

Inductive Bodies:list nat->SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |done:forall s,Bodies [] s s
 |more:forall i rest before mid after,Work i (actions i) before mid ->
    Bodies rest mid after -> Bodies (i::rest) before after.

Inductive Calls:list nat->SourceParallelWorkerTaskStore.Runtime->SourceParallelWorkerTaskStore.Runtime->Prop:=
 |finished:forall s,Calls [] s s
 |follow:forall i rest before mid after,Call i (actions i) before mid ->
    Calls rest mid after -> Calls (i::rest) before after.

Lemma lift_all order initial target :
 Bodies order initial target -> forall before,caller before=initial -> LiveReady before ->
 exists after visits,Calls order before after /\ trace before visits after /\
 caller after=target /\ stop after=stop before.
Proof.
 intro Runs. induction Runs as [s|i rest s mid target First Rest IH];intros before Caller Ready.
 - exists before,[before]. split;[constructor|split;[constructor|exact (conj Caller eq_refl)]].
 - rewrite <-Caller in First.
   destruct (lift_one _ _ _ _ Ready First) as (next & events & Start & Prefix & Equal & Same & LiveNow).
   destruct (IH next Equal LiveNow) as (after & tail & Ended & Suffix & Final & Back).
   destruct (join _ _ _ Prefix _ _ Suffix) as (visits & History & _).
   exists after,visits. split;[econstructor;[exact Start|exact Ended]|].
   exact (conj History (conj Final (eq_trans Back Same))).
Qed.

Definition Drained order mid (log:SourceParallelWorkerControlProjection.Logs) out target :=
 Permutation order (seq 0 jobs) /\
 exists runtime visits ticks reference after,
 Calls order out runtime /\ trace out visits runtime /\
 caller runtime=target /\ stop runtime=stop out /\
 SourceTypedRefGetCall.Call SourceParallelTaskRegistration.Drain unit 0 (SourceParallelWorkerStopSuffix.drainRef mid) ticks reference
   (SourceParallelTaskReport.drain (seq 0 jobs)) /\ length ticks<=3 /\
 SourceParallelStoredTaskEffects.Runs mode fuel pins ds hash parts base gate jobs sharedId (SourceParallelWorkerStopSuffix.origins mid) 0
   (SourceParallelTaskReport.drain (seq 0 jobs)) (SourceParallelWorkerTaskStore.state runtime (SourceParallelWorkerRegisteredHistory.resumed atLane mid))
   (map (SourceParallelWorkerRegisteredHistory.waited atLane) (seq 0 jobs)) after tt /\
 SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime after) /\ SourceParallelWorkerStopDrain.Frame runtime (SourceParallelWorkerTaskStore.runtime after) /\
 caller (SourceParallelWorkerTaskStore.runtime after)=target /\
 forall i,In i (seq 0 jobs) ->
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task (origin i) (start (actions i))) /\
   SourceSchedulerWorkerTrace.Runs stats (length ds) (SourceParallelWorkerControlProjection.initial (origin i))
     (log (Datatypes.S i)++extra (actions i)++SourceParallelWorkerRegisteredHistory.finish (atLane i))
     (SourceParallelWorkerTaskStore.control (SourceParallelWorkerRegisteredHistory.returned (atLane i))) /\
   SourceParallelWorkerTaskStore.tasks after i=Some (SourceParallelWorkerTaskStore.Completed (origin i) (SourceParallelWorkerRegisteredHistory.reply atLane i)).

Theorem drain stride programs prior old later entry tStart committed cleanup site
 actors mid log out order target :
 history stride programs prior old later entry tStart (seq 0 jobs)
   committed cleanup site actors mid log ->
 SourceParallelWorkerStopSuffix.Valid hash base gate ds jobs mid -> SourceParallelWorkerStopCleanup.Cleanup mid out ->
 (forall i,In i (seq 0 jobs) -> exists birth,
    SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task birth (start (actions i)))) ->
 LiveReady out -> Permutation order (seq 0 jobs) ->
 Bodies order (caller out) target -> Drained order mid log out target.
Proof.
 intros History Valid Walk Positions Ready Order Runs.
 destruct History as (early & refined & shutdown & table & ticks & reference &
   _ & _ & _ & _ & _ & Read & Bound & _ & Absent & Present).
 assert (Fit:forall i,In i (seq 0 jobs) ->
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task (origin i) (start (actions i))) /\
   SourceSchedulerWorkerTrace.Runs stats (length ds) (SourceParallelWorkerControlProjection.initial (origin i)) (log (Datatypes.S i))
     (SourceParallelWorkerControlProjection.control (length ds) (start (actions i)))).
 { intros i At. destruct (Positions i At) as [birth Task].
   destruct (Present i At) as (_ & pc & Actual & Path).
   assert (Equal:pc=start (actions i)) by congruence. subst pc.
   exact (conj Actual Path). }
 assert (Free:forall i,SourceParallelRefinedStopInvariant.busy (SourceParallelWorkerStopSuffix.tasks mid) (Datatypes.S i)=false).
 { intro i. unfold SourceParallelRefinedStopInvariant.busy. destruct (in_dec Nat.eq_dec i (seq 0 jobs)) as [Inside|Outside].
   - rewrite (proj1 (Fit i Inside)). exact (inactive (actions i)).
   - rewrite (proj2 (Absent i Outside)). reflexivity. }
 pose proof (SourceParallelWorkerRegisteredHistory.ready ds hash base gate jobs _ _ Valid Walk Free) as StopReady.
 destruct (lift_all _ _ _ Runs out eq_refl Ready)
   as (runtime & visits & Steps & Trace & Final & Same).
 assert (Now:SourceParallelWorkerStopDrain.Ready runtime).
 { unfold SourceParallelWorkerStopDrain.Ready. change (SourceParallelCallerMachine.stop SourceParallelWorkerTaskStore.Value runtime=SourceParallelCallerMachine.stop SourceParallelWorkerTaskStore.Value out) in Same.
   rewrite Same. exact StopReady. }
 assert (Has:forall i,In i (seq 0 jobs) ->
   SourceParallelWorkerTaskStore.tasks (SourceParallelWorkerTaskStore.state runtime (SourceParallelWorkerRegisteredHistory.resumed atLane mid)) i=Some (SourceParallelWorkerRegisteredHistory.working sharedId true atLane i)).
 { intros i At. cbn [SourceParallelWorkerTaskStore.tasks]. unfold SourceParallelWorkerRegisteredHistory.resumed. rewrite (proj1 (Fit i At)). reflexivity. }
 destruct (SourceParallelWorkerRegisteredHistory.wait mode fuel pins ds hash parts base gate jobs sharedId true atLane
   (SourceParallelWorkerStopSuffix.origins mid) (seq 0 jobs) (seq_NoDup jobs 0)
   (SourceParallelWorkerTaskStore.state runtime (SourceParallelWorkerRegisteredHistory.resumed atLane mid)) Now Has)
   as (after & Drain & After & Frame & Replies).
 split;[exact Order|]. exists runtime,visits,ticks,reference,after.
 split;[exact Steps|split;[exact Trace|split;[exact Final|split;[exact Same|]]]].
 split;[exact Read|split;[exact Bound|split;[exact Drain|split;[exact After|]]]].
 split;[exact Frame|split;[exact (eq_trans (proj1 Frame) Final)|]].
 intros i At. destruct (Fit _ At) as [Task Path].
 split;[exact Task|split;[|exact (Replies _ At)]].
 eapply SourceSchedulerWorkerTrace.append;[exact Path|exact (extend ds (actions i))].
Qed.
End Actions.
End Program.

(** No other actor can tick a newly initialized drain. In particular the
    existential registration from RH.registered must be the same one as
    the supplied shutdown, even when the two proofs chose separate swaps. *)
Definition fresh:SourceTypedRefProtocol.State SourceParallelTaskRegistration.Drain unit:=SourceTypedRefProtocol.initial (SourceParallelTaskEffects.Return tt).
Definition pending handles:=SourceTypedRefProtocol.update fresh 0 (SourceTypedRefProtocol.WaitingSwap (SourceParallelTaskReport.drain handles)).
Definition written handles:=SourceTypedRefProtocol.mkState (Some (SourceParallelTaskReport.drain handles))
 (SourceTypedRefProtocol.replace (SourceTypedRefProtocol.threads (pending handles)) 0 (SourceTypedRefProtocol.Returned (inl (SourceParallelTaskEffects.Return tt)))).

Lemma quiet handles events out :
 SourceTypedRefTickRuns.Runs SourceParallelTaskRegistration.Drain unit (written handles) events out -> out=written handles.
Proof.
 intro Run. inversion Run as [|s who event mid rest last First Tail];subst.
 - reflexivity.
 - destruct who;discriminate First.
Qed.

Lemma unique handles events out previous :
 SourceParallelTaskRegistration.setDrain 0 handles fresh events out previous -> out=written handles.
Proof.
 intros (mid & Invoke & Ticks & Cell & Returned).
 change (Some (pending handles)=Some mid) in Invoke. injection Invoke as At. subst mid.
 inversion Ticks as [|s who event next rest last First Tail];subst.
 - discriminate Returned.
 - destruct who;[|discriminate First].
   change (Some (written handles,SourceTypedRefProtocol.Swapped 0 (SourceParallelTaskEffects.Return tt) (SourceParallelTaskReport.drain handles))=
     Some (next,event)) in First.
   injection First as Same Other. subst next. exact (quiet _ _ _ Tail).
Qed.

Section Registration.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat).
Local Notation step := (SourceParallelInstallSpawnPrefix.Step mode fuel pins ds hash parts base gate jobs 0 sharedId true).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId true).

Lemma store s handles events out :
 step s (SourceParallelInstallSpawnPrefix.DrainStored handles events) out -> SourceParallelInstallSpawnPrefix.drainRef s=fresh ->
 SourceParallelInstallSpawnPrefix.drainRef out=written handles.
Proof.
 intro Run. inversion Run;subst. cbn [SourceParallelInstallSpawnPrefix.drainRef]. intro Empty.
 match goal with
 | Actual:SourceParallelTaskRegistration.setDrain _ _ _ _ _ _ |- _ =>
     rewrite Empty in Actual;exact (unique _ _ _ _ Actual)
 end.
Qed.

Lemma counters s out : step s SourceParallelInstallSpawnPrefix.CountersAllocated out -> SourceParallelInstallSpawnPrefix.drainRef out=SourceParallelInstallSpawnPrefix.drainRef s.
Proof. intro Run. inversion Run;reflexivity. Qed.

Lemma registration s handles events out :
 steps s [SourceParallelInstallSpawnPrefix.DrainStored handles events;SourceParallelInstallSpawnPrefix.CountersAllocated] out ->
 SourceParallelInstallSpawnPrefix.drainRef s=fresh -> SourceParallelInstallSpawnPrefix.drainRef out=written handles.
Proof.
 intros Run Empty.
 inversion Run as [|a event mid rest b First Tail];subst.
 inversion Tail as [|a event next rest b Second Last];subst.
 inversion Last;subst. rewrite (counters _ _ Second). exact (store _ _ _ _ First Empty).
Qed.
End Registration.

Section Selected.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat).
Local Notation ds := ([d]).
Local Notation run := (SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true).
Local Notation init := (fun k=>SourceParallelCallerMachine.initial SourceParallelWorkerClaimMachine.Value ds hash base gate 2 (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs).
Local Notation program := (SourceParallelWorkerRegisteredHistory.History mode fuel pins ds hash parts base gate 2 sharedId true).
Local Notation ready := (LiveReady mode fuel pins ds hash parts base gate 2).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation register := (registration mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation packet := (SourceParallelSelectedResolve.packet d hash parts).

Definition selected result ts te i :=
 match i with
 |0=>Install SourceStats.empty None 1 1 0 ts te (packet result)
 |_=>Unchanged (SourceParallelWorkerRegisteredHistory.position false SourceStats.empty 2 1)
 end.

Lemma live_ready tStart k total times ms ns flush error out :
 run tStart k total times ms ns flush error out -> ready out.
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Actual & Loop & Caught & saved & actors & mid & Stop & First & Second & Walk & Effects).
 assert (Same:live (init k)=live (SourceParallelInstallSpawnPrefix.countersNew (SourceParallelWorkerRefinedFoundation.common entry))).
 { change (live (init k)=live (SourceParallelWorkerRefinedFoundation.common entry)).
   rewrite (SourceParallelWorkerStopRaceCatch.refined_live _ _ _ Lock),SourceParallelWorkerRefinedFoundation.embedded_common,
     (SourceParallelWorkerStopRaceCatch.claim_live _ _ _ _ _ _ _ _ _ _ Run). reflexivity. }
 pose proof (SourceParallelWorkerStopRaceCatch.reattach _ failed (init k) _ _ _ Same Actual) as Reported.
 destruct (SourceParallelRuntimeControlledReport.actual mode fuel pins ds hash parts base gate 2 0 _ _ _ _ _ Reported)
   as [visits Trace].
 exists (Datatypes.S k),SourceParallelWorkerStopReachable.idle_programs,(attach (init k) (live failed)),visits.
 split;[exact Trace|split].
 - rewrite (SourceParallelRuntimeCleanupTrace.frame SourceParallelWorkerClaimMachine.Value _ _ (proj1 Effects)).
   change (live (SourceParallelWorkerStopSuffix.common mid)=live failed). rewrite (SourceParallelSelectedTiming.live_stop _ _ _ Stop). reflexivity.
 - intro i. exact (remain_idle 0 _ (init k) (attach (init k) (live failed)) _
     (Datatypes.S i) Reported ltac:(discriminate) eq_refl).
Qed.

(** The very same registration, shutdown and cleanup produced the live
    claim used by the installer. No independent final PC table is supplied. *)
Lemma captured tStart k total times ms ns flush error out result ts te :
 run tStart k total times ms ns flush error out ->
 SourceParallelSelectedClaim.live_record (caller out) /\
 exists old entry failed actors mid log,
 program (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs SourceParallelSelectedClaim.schedule old [2;2;2] entry
   tStart [0;1] failed true SourceParallelWorkerStopSuffix.ExceptionalStop actors mid log /\
 SourceParallelWorkerStopSuffix.Valid hash base gate ds 2 mid /\ SourceParallelWorkerStopCleanup.Cleanup mid out /\
 forall i,In i [0;1] -> exists birth,
   SourceParallelWorkerStopSuffix.tasks mid (Datatypes.S i)=Some (SourceParallelWorkerRefinedFoundation.task birth (start (selected result ts te i))).
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Actual & Loop & Caught & _).
 destruct Caught as (writes & saved & Register & firstActors & blocked & mid & visits &
   Bound & Nonzero & Block & PC & Owner & Busy & ReleaseRun & Trace & Site & All &
   Second & Walk & Effects & Serial & Full & Readable).
 pose proof (SourceParallelWorkerStopCleanup.append _ _ _ Block _ _ ReleaseRun) as Stop.
 pose proof (SourceParallelWorkerStopCaller.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k)
   total 0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 assert (Begin:SourceParallelSelectedStopped.Active (SourceParallelWorkerStopSuffix.view
   (SourceParallelWorkerStopCaller.incoming entry tStart [0;1] saved failed true SourceParallelWorkerStopSuffix.ExceptionalStop)) (origin 0)).
 { split;[exact (proj1 Entry)|]. change (SourceParallelSelectedClaim.live_record (caller failed)).
   rewrite (proj1 Frame). exact (proj2 Entry). }
 destruct (SourceParallelSelectedStopped.suffix _ _ _ _ Stop Begin) as [First Held].
 split.
 - rewrite (SourceParallelRuntimeCleanupTrace.frame SourceParallelWorkerClaimMachine.Value _ _ (proj1 Effects)). exact Held.
 - assert (Phase:SourceParallelWorkerRefinedFoundation.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1]).
   { exact (eq_trans (proj1 (proj2 (SourceParallelWorkerRegisteredHistory.refined_frame _ _ _ Lock))) Main). }
   assert (Empty:SourceParallelWorkerRefinedFoundation.drainRef entry=fresh).
   { rewrite (SourceParallelWorkerStopCaller.refined_drain _ _ _ Lock). exact (SourceParallelWorkerStopCaller.claim_drain _ _ _ _ _ _ _ _ _ _ Run). }
   destruct (SourceParallelWorkerRegisteredHistory.registered mode fuel pins ds hash parts base gate 2 sharedId true
     (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs _ old [2;2;2] entry tStart [0;1] Run Lock Phase)
     as (_ & _ & stored & (events & Steps & _ & _) & Continue).
   assert (Equal:stored=saved).
   { exact (eq_trans (register _ _ _ _ Steps Empty) (eq_sym (register _ _ _ _ Register Empty))). }
   subst stored.
   destruct (Continue _ _ _ _ _ Frame Stop) as (_ & Valid & log & History).
   exists old,entry,failed. eexists. exists mid,log.
   split;[exact History|split;[exact Valid|split;[exact Walk|]]].
   intros i [Same|[Same|Impossible]];[subst i|subst i|contradiction].
   + exists (origin 0). exact First.
   + exists (origin 1). exact Second.
Qed.

Theorem interrupted tStart k total times ms ns flush error ts te :
 0<parts -> exists out result target old entry failed actors mid log,
 run tStart k total times ms ns flush error out /\
 program (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs SourceParallelSelectedClaim.schedule old [2;2;2] entry
   tStart [0;1] failed true SourceParallelWorkerStopSuffix.ExceptionalStop actors mid log /\
 SourceParallelWorkerStopCleanup.Cleanup mid out /\
 SourceParallelSelectedRelease.Completed mode fuel pins d hash parts base gate (caller out) result target /\
 Drained mode fuel pins ds hash parts base gate 2 sharedId (selected result ts te)
   [1;0] mid log out target.
Proof.
 intro Positive.
 destruct (SourceParallelSelectedRelease.installed_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (out & result & installed & visits & RaceRun & Stopped & Body & Trace & Complete & _).
 destruct (captured _ _ _ _ _ _ _ _ _ result ts te RaceRun)
   as (Held & old & entry & failed & actors & mid & log & History & Valid & Walk & Positions).
 pose proof (live_ready _ _ _ _ _ _ _ _ _ RaceRun) as Ready.
 exists out,result,(caller installed),old,entry,failed,actors,mid,log.
 split;[exact RaceRun|split;[exact History|split;[exact Walk|split;[exact Complete|]]]].
 eapply drain;[exact History|exact Valid|exact Walk|exact Positions|exact Ready| |].
 - apply perm_swap.
 - eapply more with (mid:=caller out);[reflexivity|].
   eapply more with (mid:=caller installed);[|constructor].
   split.
   + unfold SourcePromiseForeignScheduler.Valid. rewrite (proj1 Held).
     constructor;[exact SourceParallelSelectedResolve.valid_ticket|constructor].
   + exact (conj (SourceParallelSelectedClaim.owns _ Held) (proj1 Complete)).
Qed.
End Selected.
End SourceParallelWorkerInstallDrain.
Print Assumptions SourceParallelWorkerInstallDrain.drain
 SourceParallelWorkerInstallDrain.interrupted.
