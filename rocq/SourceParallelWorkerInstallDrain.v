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
Module W:=SourceParallelWorkerClaimMachine.
Module R:=SourceParallelWorkerRefinedFoundation.
Module RH:=SourceParallelWorkerRegisteredHistory.
Module P:=SourceParallelWorkerControlProjection.
Module SC:=SourceParallelWorkerStopCaller.
Module SS:=SourceParallelWorkerStopSuffix.
Module SD:=SourceParallelWorkerStopDrain.
Module SR:=SourceParallelWorkerStopReachable.
Module CL:=SourceParallelWorkerStopCleanup.
Module S:=SourceParallelRefinedStopInvariant.
Module SP:=SourceParallelInstallSpawnPrefix.
Module T:=SourceParallelWorkerTaskStore.
Module TE:=SourceParallelStoredTaskEffects.
Module TR:=SourceParallelTaskRegistration.
Module Dn:=SourceParallelTaskReport.
Module E:=SourceParallelTaskEffects.
Module C:=SourceParallelCallerMachine.
Module RT:=SourceParallelRuntimeMachine.
Module WC:=SourceSchedulerWorkerControl.
Module WT:=SourceSchedulerWorkerTrace.
Module PS:=SourcePromiseCallerScheduler.
Module Fine:=SourcePromiseFineSchedulerExecution.
Module Timing:=SourceParallelRuntimeControlledTiming.
Module Live:=SourceParallelRuntimeControlledLive.
Module Mixed:=SourceParallelRuntimeMixedLive.
Module LM:=SourceLiveMachine.
Module Cmd:=SourceLiveCommands.
Module Log:=SourceLiveCommandHistory.
Module Ref:=SourceTypedRefProtocol.
Module Tick:=SourceTypedRefTickRuns.
Module Race:=SourceParallelSelectedStopped.
Module Claim:=SourceParallelSelectedClaim.
Module Resume:=SourceParallelSelectedResolve.
Module Release:=SourceParallelSelectedRelease.
Module Timed:=SourceParallelSelectedTiming.
Module Catch:=SourceParallelWorkerStopRaceCatch.
Module Report:=SourceParallelRuntimeControlledReport.
Local Notation stats := SourceStats.WStats.
Local Notation idle := (LM.Running W.Value (Cmd.Return Mixed.Done)).
Local Notation live := (C.live W.Value).
Local Notation caller := (C.caller W.Value).
Local Notation stop := (C.stop W.Value).
Local Notation attach := (SourceParallelRuntimeLiveProgress.attached W.Value).
Local Notation enabled := SourceParallelRuntimeTimedLive.enabled.

Inductive Action:=
 |Unchanged (atBoundary:RH.Position)
 |Install (old:stats) (cont:option nat) (lo hi key ts te:nat)
    (packet:SourceParallelInstallBody.Packet).

Definition start a:=match a with
 |Unchanged p=>RH.boundary p
 |Install old cont lo hi key _ _ _=>R.Legacy (W.InstallBoundary old cont lo hi key)
 end.
Definition point a:=match a with
 |Unchanged p=>p
 |Install old _ lo hi key ts te _=>RH.position true (SourceStats.add old key ts te) lo hi
 end.
Definition extra a:list P.Event:=match a with
 |Unchanged _=>[]
 |Install old _ _ _ key ts te _=>[WC.Installed stats None (SourceStats.add old key ts te)]
 end.
Definition points (actions:nat->Action) i:=point (actions i).

Lemma extend (ds:list Declaration) a :
 WT.Runs stats (length ds) (P.control (length ds) (start a)) (extra a++RH.finish (point a))
   (T.control (RH.returned (point a))).
Proof.
 destruct a as [p|old cont lo hi key ts te packet].
 - exact (RH.finish_control ds p).
 - cbn [extra app]. eapply WT.more;[|exact (RH.finish_control ds (point
     (Install old cont lo hi key ts te packet)))]. reflexivity.
Qed.

Lemma inactive a : S.pending (start a)=false.
Proof. destruct a as [[flag old lo hi]|old cont lo hi key ts te packet];[destruct flag|];reflexivity. Qed.

Definition Idle s:=forall i,LM.actors W.Value (live s) (Datatypes.S i)=idle.

(** With all worker live programs at Return, activating a single worker
    cannot change any other worker's residual program. *)
Lemma remain_idle owner program before after value actor :
 SourceParallelRuntimeLiveControl.Call W.Value owner program before after value ->
 actor<>owner -> LM.actors W.Value (live before) actor=idle ->
 LM.actors W.Value (live after) actor=idle.
Proof.
 intros (previous & visits & At & Run & Frame & Returned) Different Ready.
 destruct (Log.history W.Value _ _ _ Run actor) as [events History].
 unfold RT.entered in History. cbn [C.live] in History.
 rewrite Log.local_other in History by exact Different.
 rewrite Ready in History. pose proof (Timed.no_more events _ History) as Same.
 change (Log.erase W.Value (LM.actors W.Value (live after) actor)=Cmd.Return Mixed.Done) in Same.
 destruct (LM.actors W.Value (live after) actor)
   as [code|f k next|f k next|f k n next];
   cbn [Log.erase] in Same;try discriminate. rewrite Same. reflexivity.
Qed.

Lemma guarded_idle i active program before after :
 Idle before -> Live.Guarded (Datatypes.S i) active program before after -> Idle after.
Proof.
 unfold Live.Guarded. destruct active.
 - intros Ready Run j. destruct (Nat.eq_dec j i) as [->|Different].
   + destruct Run as (previous & visits & At & Path & Frame & Returned). exact Returned.
   + eapply remain_idle;[exact Run|congruence|exact (Ready j)].
 - intros Ready Same. rewrite Same. exact Ready.
Qed.

Lemma reattach i active program before after current :
 live current=live before -> Live.Guarded i active program before after ->
 Live.Guarded i active program current (attach current (live after)).
Proof.
 unfold Live.Guarded. destruct active.
 - intros Same (previous & visits & At & Run & Frame & Returned).
   change (C.live Mixed.Value current=C.live Mixed.Value before) in Same.
   exists previous,visits. split;[rewrite Same;exact At|split].
   + unfold RT.entered. cbn [C.live]. rewrite Same. exact Run.
   + split;[reflexivity|exact Returned].
 - intros Same Equal. subst after. rewrite <-Same.
   apply SourceParallelRuntimeLiveProgress.attached_same.
Qed.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat).
Local Notation run := (PS.Runs mode fuel pins ds hash parts base gate jobs).
Local Notation body := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs).
Local Notation timed := (Timing.Executed mode fuel pins ds hash parts base gate jobs).
Local Notation trace := (RT.Trace W.Value mode fuel pins ds hash parts base gate jobs).
Local Notation join := (SourceParallelRuntimeAppend.append W.Value mode fuel pins ds hash parts base gate jobs).
Local Notation guarded := (Live.complete mode fuel pins ds hash parts base gate jobs).
Local Notation actual := (Live.actual mode fuel pins ds hash parts base gate jobs).
Local Notation origin := (SD.birth sharedId true).
Local Notation history := (RH.History mode fuel pins ds hash parts base gate jobs sharedId true).

Definition LiveReady current:=exists stride programs previous visits,
 trace (C.initial W.Value ds hash base gate jobs stride programs) visits previous /\
 live current=live previous /\ Idle previous.

(** Extract an actual caller history directly from ownership and the
    installer controls. Cleanup may already have resolved this promise. *)
Lemma caller_run owner key before after packet :
 SourcePromiseForeignScheduler.Valid (PS.shared before) ->
 SourcePromiseClaimedPhase.Owns (Fine.records (PS.shared before)) owner key ->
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
   SourcePromiseForeignScheduler.Valid (PS.shared before) /\
   SourcePromiseClaimedPhase.Owns (Fine.records (PS.shared before)) (Datatypes.S i) key /\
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
   destruct (guarded (Datatypes.S i) (enabled before) (Cmd.begin i key ts)
     stride programs visits prev Mixed.Done Prefix (Ready i)
     (SourceLiveProgramBounds.begin _ _ i key ts)) as (first & Begin & _).
   pose proof (guarded_idle _ _ _ _ _ Ready Begin) as ReadyNow.
   destruct (actual _ _ _ _ _ Begin) as [startVisits Start].
   destruct (join _ _ _ Prefix _ _ Start) as (started & Began & _).
   destruct (guarded (Datatypes.S i) (enabled before) (Cmd.idle i) stride programs
     started first Mixed.Done Began (ReadyNow i) (SourceLiveProgramBounds.idle _ _ i))
     as (last & Ended & _).
   pose proof (guarded_idle _ _ _ _ _ ReadyNow Ended) as ReadyLast.
   destruct (actual _ _ _ _ _ Ended) as [endVisits EndTrace].
   destruct (join _ _ _ Began _ _ EndTrace) as (finished & History & _).
   set (begun:=attach before (live first)).
   set (middle:=C.scheduled W.Value begun target).
   set (out:=attach middle (live last)).
   pose proof (reattach (Datatypes.S i) (enabled before) (Cmd.begin i key ts)
     prev first before Same Begin) as BeginHere.
   pose proof (reattach (Datatypes.S i) (enabled before) (Cmd.idle i)
     first last middle eq_refl Ended) as EndHere.
   destruct (actual _ _ _ _ _ BeginHere) as [firstVisits Earlier].
   destruct (C.lift W.Value mode fuel pins ds hash parts base gate jobs
     _ _ Path begun eq_refl) as [inner Body].
   pose proof (RT.included W.Value mode fuel pins ds hash parts base gate jobs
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

Inductive Bodies:list nat->PS.State->PS.State->Prop:=
 |done:forall s,Bodies [] s s
 |more:forall i rest before mid after,Work i (actions i) before mid ->
    Bodies rest mid after -> Bodies (i::rest) before after.

Inductive Calls:list nat->T.Runtime->T.Runtime->Prop:=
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

Definition Drained order mid (log:P.Logs) out target :=
 Permutation order (seq 0 jobs) /\
 exists runtime visits ticks reference after,
 Calls order out runtime /\ trace out visits runtime /\
 caller runtime=target /\ stop runtime=stop out /\
 SourceTypedRefGetCall.Call TR.Drain unit 0 (SS.drainRef mid) ticks reference
   (Dn.drain (seq 0 jobs)) /\ length ticks<=3 /\
 TE.Runs mode fuel pins ds hash parts base gate jobs sharedId (SS.origins mid) 0
   (Dn.drain (seq 0 jobs)) (T.state runtime (RH.resumed atLane mid))
   (map (RH.waited atLane) (seq 0 jobs)) after tt /\
 SD.Ready (T.runtime after) /\ SD.Frame runtime (T.runtime after) /\
 caller (T.runtime after)=target /\
 forall i,In i (seq 0 jobs) ->
   SS.tasks mid (Datatypes.S i)=Some (R.task (origin i) (start (actions i))) /\
   WT.Runs stats (length ds) (P.initial (origin i))
     (log (Datatypes.S i)++extra (actions i)++RH.finish (atLane i))
     (T.control (RH.returned (atLane i))) /\
   T.tasks after i=Some (T.Completed (origin i) (RH.reply atLane i)).

Theorem drain stride programs prior old later entry tStart committed cleanup site
 actors mid log out order target :
 history stride programs prior old later entry tStart (seq 0 jobs)
   committed cleanup site actors mid log ->
 SS.Valid hash base gate ds jobs mid -> CL.Cleanup mid out ->
 (forall i,In i (seq 0 jobs) -> exists birth,
    SS.tasks mid (Datatypes.S i)=Some (R.task birth (start (actions i)))) ->
 LiveReady out -> Permutation order (seq 0 jobs) ->
 Bodies order (caller out) target -> Drained order mid log out target.
Proof.
 intros History Valid Walk Positions Ready Order Runs.
 destruct History as (early & refined & shutdown & table & ticks & reference &
   _ & _ & _ & _ & _ & Read & Bound & _ & Absent & Present).
 assert (Fit:forall i,In i (seq 0 jobs) ->
   SS.tasks mid (Datatypes.S i)=Some (R.task (origin i) (start (actions i))) /\
   WT.Runs stats (length ds) (P.initial (origin i)) (log (Datatypes.S i))
     (P.control (length ds) (start (actions i)))).
 { intros i At. destruct (Positions i At) as [birth Task].
   destruct (Present i At) as (_ & pc & Actual & Path).
   assert (Equal:pc=start (actions i)) by congruence. subst pc.
   exact (conj Actual Path). }
 assert (Free:forall i,S.busy (SS.tasks mid) (Datatypes.S i)=false).
 { intro i. unfold S.busy. destruct (in_dec Nat.eq_dec i (seq 0 jobs)) as [Inside|Outside].
   - rewrite (proj1 (Fit i Inside)). exact (inactive (actions i)).
   - rewrite (proj2 (Absent i Outside)). reflexivity. }
 pose proof (RH.ready ds hash base gate jobs _ _ Valid Walk Free) as StopReady.
 destruct (lift_all _ _ _ Runs out eq_refl Ready)
   as (runtime & visits & Steps & Trace & Final & Same).
 assert (Now:SD.Ready runtime).
 { unfold SD.Ready. change (C.stop T.Value runtime=C.stop T.Value out) in Same.
   rewrite Same. exact StopReady. }
 assert (Has:forall i,In i (seq 0 jobs) ->
   T.tasks (T.state runtime (RH.resumed atLane mid)) i=Some (RH.working sharedId true atLane i)).
 { intros i At. cbn [T.tasks]. unfold RH.resumed. rewrite (proj1 (Fit i At)). reflexivity. }
 destruct (RH.wait mode fuel pins ds hash parts base gate jobs sharedId true atLane
   (SS.origins mid) (seq 0 jobs) (seq_NoDup jobs 0)
   (T.state runtime (RH.resumed atLane mid)) Now Has)
   as (after & Drain & After & Frame & Replies).
 split;[exact Order|]. exists runtime,visits,ticks,reference,after.
 split;[exact Steps|split;[exact Trace|split;[exact Final|split;[exact Same|]]]].
 split;[exact Read|split;[exact Bound|split;[exact Drain|split;[exact After|]]]].
 split;[exact Frame|split;[exact (eq_trans (proj1 Frame) Final)|]].
 intros i At. destruct (Fit _ At) as [Task Path].
 split;[exact Task|split;[|exact (Replies _ At)]].
 eapply WT.append;[exact Path|exact (extend ds (actions i))].
Qed.
End Actions.
End Program.

(** No other actor can tick a newly initialized drain. In particular the
    existential registration from RH.registered must be the same one as
    the supplied shutdown, even when the two proofs chose separate swaps. *)
Definition fresh:Ref.State TR.Drain unit:=Ref.initial (E.Return tt).
Definition pending handles:=Ref.update fresh 0 (Ref.WaitingSwap (Dn.drain handles)).
Definition written handles:=Ref.mkState (Some (Dn.drain handles))
 (Ref.replace (Ref.threads (pending handles)) 0 (Ref.Returned (inl (E.Return tt)))).

Lemma quiet handles events out :
 Tick.Runs TR.Drain unit (written handles) events out -> out=written handles.
Proof.
 intro Run. inversion Run as [|s who event mid rest last First Tail];subst.
 - reflexivity.
 - destruct who;discriminate First.
Qed.

Lemma unique handles events out previous :
 TR.setDrain 0 handles fresh events out previous -> out=written handles.
Proof.
 intros (mid & Invoke & Ticks & Cell & Returned).
 change (Some (pending handles)=Some mid) in Invoke. injection Invoke as At. subst mid.
 inversion Ticks as [|s who event next rest last First Tail];subst.
 - discriminate Returned.
 - destruct who;[|discriminate First].
   change (Some (written handles,Ref.Swapped 0 (E.Return tt) (Dn.drain handles))=
     Some (next,event)) in First.
   injection First as Same Other. subst next. exact (quiet _ _ _ Tail).
Qed.

Section Registration.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat).
Local Notation step := (SP.Step mode fuel pins ds hash parts base gate jobs 0 sharedId true).
Local Notation steps := (SP.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId true).

Lemma store s handles events out :
 step s (SP.DrainStored handles events) out -> SP.drainRef s=fresh ->
 SP.drainRef out=written handles.
Proof.
 intro Run. inversion Run;subst. cbn [SP.drainRef]. intro Empty.
 match goal with
 | Actual:TR.setDrain _ _ _ _ _ _ |- _ =>
     rewrite Empty in Actual;exact (unique _ _ _ _ Actual)
 end.
Qed.

Lemma counters s out : step s SP.CountersAllocated out -> SP.drainRef out=SP.drainRef s.
Proof. intro Run. inversion Run;reflexivity. Qed.

Lemma registration s handles events out :
 steps s [SP.DrainStored handles events;SP.CountersAllocated] out ->
 SP.drainRef s=fresh -> SP.drainRef out=written handles.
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
Local Notation run := (Race.Interrupted mode fuel pins d hash parts base gate sharedId true).
Local Notation init := (fun k=>C.initial W.Value ds hash base gate 2 (Datatypes.S k) SR.idle_programs).
Local Notation program := (RH.History mode fuel pins ds hash parts base gate 2 sharedId true).
Local Notation ready := (LiveReady mode fuel pins ds hash parts base gate 2).
Local Notation origin := (SD.birth sharedId true).
Local Notation register := (registration mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation packet := (Resume.packet d hash parts).

Definition selected result ts te i :=
 match i with
 |0=>Install SourceStats.empty None 1 1 0 ts te (packet result)
 |_=>Unchanged (RH.position false SourceStats.empty 2 1)
 end.

Lemma live_ready tStart k total times ms ns flush error out :
 run tStart k total times ms ns flush error out -> ready out.
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Actual & Loop & Caught & saved & actors & mid & Stop & First & Second & Walk & Effects).
 assert (Same:live (init k)=live (SP.countersNew (R.common entry))).
 { change (live (init k)=live (R.common entry)).
   rewrite (Catch.refined_live _ _ _ Lock),R.embedded_common,
     (Catch.claim_live _ _ _ _ _ _ _ _ _ _ Run). reflexivity. }
 pose proof (Catch.reattach _ failed (init k) _ _ _ Same Actual) as Reported.
 destruct (Report.actual mode fuel pins ds hash parts base gate 2 0 _ _ _ _ _ Reported)
   as [visits Trace].
 exists (Datatypes.S k),SR.idle_programs,(attach (init k) (live failed)),visits.
 split;[exact Trace|split].
 - rewrite (SourceParallelRuntimeCleanupTrace.frame W.Value _ _ (proj1 Effects)).
   change (live (SS.common mid)=live failed). rewrite (Timed.live_stop _ _ _ Stop). reflexivity.
 - intro i. exact (remain_idle 0 _ (init k) (attach (init k) (live failed)) _
     (Datatypes.S i) Reported ltac:(discriminate) eq_refl).
Qed.

(** The very same registration, shutdown and cleanup produced the live
    claim used by the installer. No independent final PC table is supplied. *)
Lemma captured tStart k total times ms ns flush error out result ts te :
 run tStart k total times ms ns flush error out ->
 Claim.live_record (caller out) /\
 exists old entry failed actors mid log,
 program (Datatypes.S k) SR.idle_programs Claim.schedule old [2;2;2] entry
   tStart [0;1] failed true SS.ExceptionalStop actors mid log /\
 SS.Valid hash base gate ds 2 mid /\ CL.Cleanup mid out /\
 forall i,In i [0;1] -> exists birth,
   SS.tasks mid (Datatypes.S i)=Some (R.task birth (start (selected result ts te i))).
Proof.
 intros (old & entry & failed & text & Run & Main & Task & Wait & Lock & Entry &
   Actual & Loop & Caught & _).
 destruct Caught as (writes & saved & Register & firstActors & blocked & mid & visits &
   Bound & Nonzero & Block & PC & Owner & Busy & ReleaseRun & Trace & Site & All &
   Second & Walk & Effects & Serial & Full & Readable).
 pose proof (CL.append _ _ _ Block _ _ ReleaseRun) as Stop.
 pose proof (SC.loop_frame mode fuel pins ds hash parts base gate 2 (Datatypes.S k)
   total 0 _ _ _ _ _ _ _ Loop eq_refl) as Frame.
 assert (Begin:Race.Active (SS.view
   (SC.incoming entry tStart [0;1] saved failed true SS.ExceptionalStop)) (origin 0)).
 { split;[exact (proj1 Entry)|]. change (Claim.live_record (caller failed)).
   rewrite (proj1 Frame). exact (proj2 Entry). }
 destruct (Race.suffix _ _ _ _ Stop Begin) as [First Held].
 split.
 - rewrite (SourceParallelRuntimeCleanupTrace.frame W.Value _ _ (proj1 Effects)). exact Held.
 - assert (Phase:R.mainPC entry=SP.RegisterDrain tStart [0;1]).
   { exact (eq_trans (proj1 (proj2 (RH.refined_frame _ _ _ Lock))) Main). }
   assert (Empty:R.drainRef entry=fresh).
   { rewrite (SC.refined_drain _ _ _ Lock). exact (SC.claim_drain _ _ _ _ _ _ _ _ _ _ Run). }
   destruct (RH.registered mode fuel pins ds hash parts base gate 2 sharedId true
     (Datatypes.S k) SR.idle_programs _ old [2;2;2] entry tStart [0;1] Run Lock Phase)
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
 program (Datatypes.S k) SR.idle_programs Claim.schedule old [2;2;2] entry
   tStart [0;1] failed true SS.ExceptionalStop actors mid log /\
 CL.Cleanup mid out /\
 Release.Completed mode fuel pins d hash parts base gate (caller out) result target /\
 Drained mode fuel pins ds hash parts base gate 2 sharedId (selected result ts te)
   [1;0] mid log out target.
Proof.
 intro Positive.
 destruct (Release.installed_fault mode fuel pins d hash parts base gate sharedId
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
     constructor;[exact Resume.valid_ticket|constructor].
   + exact (conj (Claim.owns _ Held) (proj1 Complete)).
Qed.
End Selected.
End SourceParallelWorkerInstallDrain.
Print Assumptions SourceParallelWorkerInstallDrain.drain
 SourceParallelWorkerInstallDrain.interrupted.
