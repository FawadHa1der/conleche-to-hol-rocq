(** ParInstall.lean 994-1024. A finite schedule in which Main runs
    through allocation, the first Live.report and the fault handler
    before any worker starts. The declarations are nonempty. The error
    comes from WriteStderr or FlushStderr after two successful clocks.
    Both the claim machine and the spawn prefix allocate the same
    handles. The mixed postcommit and worker shutdown use the same
    runtime, with no loop, registration or lock hypotheses.

    This is one schedule. General interference, successful acquisition
    and a native task allocation correspondence are separate questions. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceLiveCommands
 SourceParallelWorkerStopAcquired SourceParallelWorkerStopCaller
 SourceParallelWorkerStopCleanup SourceParallelWorkerStopSuffix
 SourceParallelWorkerClaimMachine SourceParallelWorkerClaimAllocation
 SourceParallelRefinedNotificationTransport SourceParallelCallerMachine
 SourceParallelInstallSpawnPrefix SourceParallelInstallTaskOrigins
 SourceParallelTaskEffects SourceParallelTaskReport SourceParallelTaskRegistration
 SourceParallelRuntimeControlledLoop SourceParallelRuntimeControlledReport
 SourceParallelRuntimeControlledHeartbeat SourceParallelRuntimeMachine
 SourceParallelRuntimeMixedLive SourceParallelRuntimeStopControlCleanup
 SourceParallelRuntimeCleanupTrace SourceParallelInstallHeartbeat
 SourceParallelPostCommitProgram SourceParallelPostCommitControl
 SourceParallelPostCommitIO SourcePromiseReportedProgram SourcePublishedCommit
 SourcePromiseInstallerResources SourceSchedulerPublicationReleaseReady
 SourceTypedRefProtocol SourceSerialHeartbeat SourceProcessEffects SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopReachable.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.

Definition projected s := SourceParallelInstallSpawnPrefix.state
 (W.common s) (W.origins s) (W.drainRef s) (W.mainPC s).

Section Spawn.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (tStart:nat).
Local Notation history := (W.Runs ds hash base gate jobs sharedId noMark).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts
 base gate jobs 0 sharedId noMark).
Local Notation handles := (seq 0 jobs).

Lemma remaining n : forall s lane, lane+n=jobs ->
 W.mainPC s=SourceParallelInstallSpawnPrefix.Spawning tStart lane (seq 0 lane) ->
 W.origins s=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 (seq 0 lane) ->
 exists old events,
 history s (repeat 0 (Datatypes.S n)) old /\
 steps (projected s) events (projected old) /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 W.common old=W.common s.
Proof.
 induction n as [|n IH]; intros s lane Count At Ledger.
 - assert (Equal : lane=jobs) by lia. subst lane.
   eexists. exists [SourceParallelInstallSpawnPrefix.SpawnLoopEnded]. split.
   + eapply W.more; [eapply W.spawn_done; exact At|constructor].
   + split; [|split; reflexivity].
     unfold projected. rewrite At. eapply SourceParallelInstallSpawnPrefix.more;
       [apply SourceParallelInstallSpawnPrefix.spawn_done|constructor].
 - assert (Inside : lane<jobs) by lia.
   assert (Fresh : SourceParallelInstallTaskOrigins.Fresh lane (W.origins s)).
   { unfold SourceParallelInstallTaskOrigins.Fresh.
     rewrite Ledger, SourceParallelInstallTaskOrigins.ordered_handles.
     intro Member. apply in_seq in Member. lia. }
   assert (Next : exists mid,
     W.Step ds hash base gate jobs sharedId noMark s 0 mid /\
     SourceParallelInstallSpawnPrefix.Step mode fuel pins ds hash parts base gate jobs 0
       sharedId noMark (projected s)
       (SourceParallelInstallSpawnPrefix.TaskCreated lane
         (SourceParallelInstallTaskOrigins.worker sharedId noMark lane)) (projected mid) /\
     W.mainPC mid=SourceParallelInstallSpawnPrefix.Spawning tStart (Datatypes.S lane)
       (seq 0 (Datatypes.S lane)) /\
     W.origins mid=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0
       (seq 0 (Datatypes.S lane)) /\
     W.common mid=W.common s).
   { eexists. split; [eapply W.spawn; [exact At|exact Inside]|].
     split.
     - unfold projected. rewrite At.
       apply SourceParallelInstallSpawnPrefix.spawn; assumption.
     - rewrite SourceParallelWorkerClaimAllocation.sequence_snoc. split; [reflexivity|].
       split; [|reflexivity]. cbn [W.origins].
       unfold SourceParallelInstallTaskOrigins.allocate.
       rewrite Ledger,SourceParallelInstallTaskOrigins.ordered_snoc,length_seq.
       reflexivity. }
   destruct Next as (mid & First & Project & Phase & Origins & Same).
   destruct (IH mid (Datatypes.S lane) ltac:(lia) Phase Origins)
     as (old & events & Rest & Later & Done & Frame).
   exists old. eexists. split; [eapply W.more; [exact First|exact Rest]|].
   split; [eapply SourceParallelInstallSpawnPrefix.more; [exact Project|exact Later]|].
   exact (conj Done (eq_trans Frame Same)).
Qed.

Theorem allocation stride programs :
 let initial := W.initial ds hash base gate jobs stride programs in
 exists old events,
 history initial (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 steps (projected initial) events (projected old) /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 W.common old=W.common initial.
Proof.
 intro initial.
 assert (First : exists mid, W.Step ds hash base gate jobs sharedId noMark initial 0 mid /\
   SourceParallelInstallSpawnPrefix.Step mode fuel pins ds hash parts base gate jobs 0
     sharedId noMark (projected initial) (SourceParallelInstallSpawnPrefix.Nanos tStart)
     (projected mid) /\
   W.mainPC mid=SourceParallelInstallSpawnPrefix.Spawning tStart 0 [] /\
   W.origins mid=[] /\ W.common mid=W.common initial).
 { eexists. split; [eapply W.clock with (time:=tStart);reflexivity|].
   split; [apply SourceParallelInstallSpawnPrefix.clock|split; [reflexivity|split;reflexivity]]. }
 destruct First as (mid & Clock & Project & Phase & Origins & Same).
 destruct (remaining jobs mid 0 eq_refl Phase Origins)
   as (old & events & Rest & Later & Done & Frame).
 exists old. eexists. split; [eapply W.more; [exact Clock|exact Rest]|].
 split; [eapply SourceParallelInstallSpawnPrefix.more; [exact Project|exact Later]|].
 exact (conj Done (eq_trans Frame Same)).
Qed.

Lemma append a events b : steps a events b ->
 forall more c, steps b more c -> steps a (events++more) c.
Proof.
 intro Run. induction Run as [s|s event mid rest out First Later IH].
 - intros more c Last. exact Last.
 - intros more c Last. cbn [app]. eapply SourceParallelInstallSpawnPrefix.more;
     [exact First|exact (IH more c Last)].
Qed.
End Spawn.

(** Reusable at later acquisition points. A returned installer resource
    already contains the three conditions used by the mutex suffix. *)
Lemma installer_ready runtime :
 SourcePromiseInstallerResources.Ready 0 (C.caller W.Value runtime) ->
 SourceParallelWorkerStopAcquired.Uncontended runtime.
Proof.
 intros [[Counters Ready Phase Buffer Free] Other].
 exact (conj Ready (conj Phase Free)).
Qed.

Definition idle_programs (_:nat) : SourceLiveCommands.Program W.Value :=
 SourceLiveCommands.Return SourceParallelRuntimeMixedLive.Done.

Definition emitted (flush:bool) (line error:Text) : Trace :=
 if flush then
   [Response (UnitOp (SourceProcessEffects.WriteStderr line)) (inr tt);
    Response (UnitOp SourceProcessEffects.FlushStderr) (inl error)]
 else
   [Response (UnitOp (SourceProcessEffects.WriteStderr line)) (inl error)].

Lemma fault_output flush line error :
 Runs (SourceSerialHeartbeat.writeFlush line) (emitted flush line error) (Fault error).
Proof.
 destruct flush; cbn [emitted]; unfold SourceSerialHeartbeat.writeFlush.
 - eapply bind_normal with (value:=tt)
     (before:=[Response (UnitOp (SourceProcessEffects.WriteStderr line)) (inr tt)])
     (after:=[Response (UnitOp SourceProcessEffects.FlushStderr) (inl error)]).
   + constructor; [exact I|constructor].
   + constructor; [reflexivity|constructor].
 - apply bind_fault. constructor; [reflexivity|constructor].
Qed.

Definition first_trace d total t0 (ms ns:nat) flush error text : Trace :=
 Response MonoMs (inr ms)::Response MonoNanos (inr ns)::
 emitted flush (SourceParallelInstallHeartbeat.line 0 total d ms t0 text) error.

Section Failure.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool) (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text).
Local Notation ds := (d::rest).
Local Notation stride := (Datatypes.S k).
Local Notation t0 := (SourceParallelPostCommitIO.t0 times).
Local Notation handles := (seq 0 jobs).
Local Notation initial := (W.initial ds hash base gate jobs stride idle_programs).
Local Notation start := (C.initial W.Value ds hash base gate jobs stride idle_programs).
Local Notation report_call := (SourceParallelRuntimeControlledReport.Call 0 ns
 (SourceParallelInstallHeartbeat.label ds) start).
Local Notation events := (first_trace d total t0 ms ns flush error).
Local Notation program := (SourcePromiseReportedProgram.run mode fuel pins
 (SourcePublishedCommit.counters ds hash parts) ds).
Local Notation loop := (SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total t0 program start).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts
 base gate jobs 0 sharedId noMark).
Local Notation whole := (SourceParallelPostCommitProgram.whole times gate jobs stride
 tStart handles program).
Local Notation post := (SourceParallelPostCommitProgram.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total t0 whole start).
Local Notation control := (SourceParallelPostCommitControl.Run mode fuel pins ds hash parts
 base gate jobs 0 stride total times tStart handles program start).
Local Notation reached := (SourceParallelWorkerStopAcquired.Reached mode fuel pins ds hash
 parts base gate jobs sharedId noMark).

Lemma heartbeat_fault :
 exists failed text, report_call failed text /\
 loop (events text) failed [] (Fault error) /\
 SourceParallelWorkerStopAcquired.Uncontended failed.
Proof.
 destruct (SourceParallelRuntimeControlledReport.complete mode fuel pins ds hash parts base
   gate jobs 0 stride idle_programs [start] start SourceParallelRuntimeMixedLive.Done ns
   (SourceParallelInstallHeartbeat.label ds) ltac:(constructor) eq_refl)
   as (failed & text & Report).
 assert (Heartbeat : SourceParallelRuntimeControlledHeartbeat.Call ds stride 0 total d t0 0
   start (events text) failed (Fault error)).
 { unfold SourceParallelRuntimeControlledHeartbeat.Call.
   assert (Due : SourceSerialHeartbeat.due stride 0=true).
   { unfold SourceSerialHeartbeat.due. rewrite Nat.mod_small by lia. reflexivity. }
   rewrite Due. exists ms,ns,text. eexists.
   split; [exact Report|split; [exact (fault_output flush _ error)|reflexivity]]. }
 exists failed,text. split; [exact Report|split].
 - unfold SourcePromiseReportedProgram.run. cbn [SourcePromiseReportedProgram.loop].
   apply SourceParallelRuntimeControlledLoop.failed. exact Heartbeat.
 - destruct (SourceParallelWorkerStopCaller.heartbeat_frame _ _ _ _ _ _ _ _ _ _ _
     Heartbeat) as [Same _].
   apply installer_ready. rewrite Same.
   apply SourcePromiseInstallerResources.initialized.
Qed.

(** Project a concrete allocation and its own shutdown witness back
    into the ordered source prefix. In particular the drain writes the
    entire task vector and its allocated counter reference is fresh. *)
Definition Registered old :=
 exists prefix written,
 steps (projected initial) prefix
   (SourceParallelInstallSpawnPrefix.atEntry
     (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written)) /\
 P.cell written=Some (SourceParallelTaskReport.drain handles) /\
 W.origins old=SourceParallelInstallTaskOrigins.ordered sharedId noMark 0 handles.

Lemma register old prefix failed out :
 steps (projected initial) prefix (projected old) ->
 W.common old=start ->
 reached old tStart handles failed true SS.ExceptionalStop out ->
 Registered old /\ CT.stopped W.Value out /\ Readable out.
Proof.
 intros Prefix Before (ticks & written & Drain & Worker).
 set (e:=SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written).
 assert (Calls : steps (projected initial)
   (prefix ++ [SourceParallelInstallSpawnPrefix.DrainStored handles ticks;
               SourceParallelInstallSpawnPrefix.CountersAllocated])
   (SourceParallelInstallSpawnPrefix.atEntry e)).
 { eapply append; [exact Prefix|].
   unfold projected. rewrite Before in Drain |- *. exact Drain. }
 destruct (SourceParallelInstallSpawnPrefix.ready mode fuel pins ds hash parts base gate
   jobs 0 sharedId noMark start [] (W.drainRef initial) _ e ltac:(constructor) Calls)
   as [Origins [_ [_ [Cell _]]]].
 split.
 - eexists. exists written. exact (conj Calls (conj Cell Origins)).
 - destruct Worker as (actors & mid & Bound & Run & Site & Tag & Sync & Walk & Safe & Keep & Full).
   destruct Safe as [_ [_ [_ [_ [_ [Stopped _]]]]]].
   exact (Stopped Tag).
Qed.

(** All inputs are data. Among the concrete executions are both
    possible fallible output replies, for every positive stride and
    worker count. The report reference is unchanged on this catch. *)
Theorem first_failure :
 exists old failed text out,
 W.Runs ds hash base gate jobs sharedId noMark initial
   (repeat 0 (Datatypes.S (Datatypes.S jobs))) old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 Registered old /\
 report_call failed text /\
 loop (events text) failed [] (Fault error) /\
 reached old tStart handles failed true SS.ExceptionalStop out /\
 CT.stopped W.Value out /\ Readable out /\
 forall report,
 post report [SourceParallelPostCommitProgram.External (events text)]
   out report [] (Fault error) /\
 control report (events text) out report [] (Fault error).
Proof.
 destruct (allocation mode fuel pins ds hash parts base gate jobs sharedId noMark tStart
   stride idle_programs) as (old & prefix & Claims & Prefix & Phase & Before).
 change (W.common old=start) in Before.
 destruct heartbeat_fault as (failed & text & Report & Loop & Free).
 assert (Entry : SourceParallelInstallSpawnPrefix.countersNew (W.common old)=start).
 { rewrite Before. reflexivity. }
 pose proof Loop as Run. rewrite <-Entry in Run.
 destruct (SourceParallelWorkerStopAcquired.exceptional mode fuel pins ds hash parts base
   gate jobs sharedId noMark stride total times idle_programs _ old tStart handles
   Claims Phase (events text) failed [] error Run Free) as [out [Worker Post]].
 destruct (register old prefix failed out Prefix Before Worker) as [Ready [Stop Full]].
 exists old,failed,text,out. split; [exact Claims|split; [exact Phase|split; [exact Ready|]]].
 split; [exact Report|split; [exact Loop|split; [exact Worker|]]].
 split; [exact Stop|split; [exact Full|]].
 intro report. specialize (Post report). rewrite Entry in Post.
 split; [exact Post|].
 destruct Ready as [prior [written [Actual _]]].
 pose proof (SourceParallelInstallSpawnPrefix.postcommit_from_entry mode fuel pins ds hash
   parts base gate jobs 0 sharedId noMark start [] (W.drainRef initial) prior
   (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written)
   times stride total program report [SourceParallelPostCommitProgram.External (events text)]
   out report [] (Fault error) ltac:(constructor) Actual Post) as [Mixed _].
 cbn [SourceParallelPostCommitProgram.io] in Mixed. rewrite app_nil_r in Mixed.
 exact Mixed.
Qed.
End Failure.
End SourceParallelWorkerStopReachable.
Print Assumptions SourceParallelWorkerStopReachable.allocation.
Print Assumptions SourceParallelWorkerStopReachable.first_failure.
