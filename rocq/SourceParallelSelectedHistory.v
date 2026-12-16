(** One control history per actual worker. Project all three segments
    from their adjacent task PCs. Main does not alter the worker table
    while registering, reporting or walking the promises. After cleanup,
    the winner finishes its selected installTimed and the other worker
    is already returning. Join their stored replies to the same origins.
    No whole uninterrupted TaskStore.Round is assumed across cleanup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelWorkerClaimMachine SourceParallelWorkerClaimAllocation
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopSuffix
 SourceParallelWorkerStopCaller SourceParallelWorkerStopDrain SourceParallelWorkerStopReachable
 SourceParallelInstallTaskOrigins SourceParallelInstallSpawnPrefix
 SourceParallelWorkerTaskStore SourceParallelReadWorkerSelection
 SourceParallelWorkerControlProjection SourceParallelSelectedClaim
 SourceParallelSelectedStopped SourceParallelSelectedDrain SourceParallelSelectedExact
 SourceParallelSelectedResolve SourceParallelWorkerStopCleanup
 SourceSchedulerWorkerControl SourceSchedulerWorkerTrace
 SourcePromiseFineHistory SourcePromiseFineGlobalInvariant
 SourceParallelRuntimeControlledReport SourceParallelRuntimeControlledLoop
 SourceParallelPostCommitIO SourceParallelInstallHeartbeat
 SourcePromiseReportedProgram SourcePublishedCommit SourceIOEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedHistory.
Local Notation stats := SourceStats.WStats.
Local Notation empty := SourceStats.empty.
Local Notation schedule := SourceParallelSelectedClaim.schedule.
Local Notation handles := ([0;1]).
Local Notation tasks := (fun t=>SourceParallelWorkerTaskStore.control (SourceParallelWorkerTaskStore.Returning t 1 1)).
Local Notation runs := (SourceSchedulerWorkerTrace.Runs stats 1).
Definition finish timing := SourceSchedulerWorkerControl.Installed stats None timing :: SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat).
Local Notation ds := (d::[]).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation start := (fun k=>SourceParallelWorkerClaimMachine.initial ds hash base gate 2 (Datatypes.S k) SourceParallelWorkerStopReachable.idle_programs).
Local Notation first := (SourceParallelWorkerClaimMachine.Step ds hash base gate 2 sharedId true).
Local Notation created := (SourceParallelWorkerTaskStore.Runs mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation installed := (SourceParallelSelectedStopped.installing (origin 0)).
Local Notation returned := (SourceParallelWorkerRefinedFoundation.task (origin 1) (SourceParallelWorkerRefinedFoundation.Legacy (SourceParallelWorkerClaimMachine.Returning empty 2 1))).
Local Notation incoming := (fun entry tStart mid failed=>
 SourceParallelWorkerStopCaller.incoming entry tStart handles (SourceParallelWorkerStopSuffix.drainRef mid) failed true SourceParallelWorkerStopSuffix.ExceptionalStop).

Definition Prefix tStart k total times ms ns flush error entry mid log :=
 let counters:=SourceParallelInstallSpawnPrefix.countersNew (SourceParallelWorkerRefinedFoundation.common entry) in
 let t0:=SourceParallelPostCommitIO.t0 times in
 let program:=SourcePromiseReportedProgram.run mode fuel pins
   (SourcePublishedCommit.counters ds hash parts) ds in
 exists old failed text actors early lock shutdown,
 SourceParallelWorkerControlProjection.Capture first SourceParallelWorkerControlProjection.old (start k) schedule early old /\
 SourceParallelWorkerClaimMachine.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles /\
 SourceParallelWorkerControlProjection.Capture SourceParallelWorkerRefinedFoundation.Step SourceParallelWorkerRefinedFoundation.tasks (SourceParallelWorkerRefinedFoundation.embed old) [2;2;2] lock entry /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   counters failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 (Datatypes.S k) total
   t0 program counters (SourceParallelWorkerStopReachable.first_trace d total t0 ms ns flush error text) failed [] (Fault error) /\
 SourceParallelWorkerControlProjection.Capture SourceParallelWorkerStopSuffix.Step SourceParallelWorkerStopSuffix.tasks (incoming entry tStart mid failed) actors shutdown mid /\
 log=SourceParallelWorkerControlProjection.plus (SourceParallelWorkerControlProjection.plus early lock) shutdown /\
 SourceParallelWorkerControlProjection.Aligned 1 (SourceParallelWorkerControlProjection.old (start k)) early (SourceParallelWorkerControlProjection.old old) /\
 SourceParallelWorkerControlProjection.Aligned 1 (SourceParallelWorkerControlProjection.old old) lock (SourceParallelWorkerRefinedFoundation.tasks entry) /\
 SourceParallelWorkerControlProjection.Aligned 1 (SourceParallelWorkerRefinedFoundation.tasks entry) shutdown (SourceParallelWorkerStopSuffix.tasks mid).

Lemma prefix tStart k total times ms ns flush error entry mid :
 SourceParallelSelectedDrain.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid ->
 exists log,Prefix tStart k total times ms ns flush error entry mid log /\
   SourceParallelWorkerControlProjection.Aligned 1 (SourceParallelWorkerControlProjection.old (start k)) log (SourceParallelWorkerStopSuffix.tasks mid).
Proof.
 intros (old & failed & text & actors & Run & Main & Lock & At & Stop & Report & Loop & _).
 assert (Vacant:SourceParallelWorkerClaimAllocation.Future (start k))
   by (intro observer;reflexivity).
 destruct (SourceParallelWorkerControlProjection.old_trace ds hash base gate 2 sharedId true _ _ _ Run Vacant)
   as (early & Spawn & Earlier).
 destruct (SourceParallelWorkerControlProjection.refined_trace 1 _ _ _ Lock) as (lock & Acquire & Locked).
 destruct (SourceParallelWorkerControlProjection.stop_trace 1 _ _ _ Stop) as (shutdown & Steps & Later).
 exists (SourceParallelWorkerControlProjection.plus (SourceParallelWorkerControlProjection.plus early lock) shutdown). split.
 - exists old,failed,text,actors,early,lock,shutdown.
   split;[exact Spawn|split;[exact Main|split;[exact Acquire|]]].
   split;[exact Report|split;[exact Loop|split;[exact Steps|]]].
   split;[reflexivity|exact (conj Earlier (conj Locked Later))].
 - exact (SourceParallelWorkerControlProjection.chain 1 (SourceParallelWorkerControlProjection.old (start k)) (SourceParallelWorkerRefinedFoundation.tasks entry) (SourceParallelWorkerStopSuffix.tasks mid) _ _
     (SourceParallelWorkerControlProjection.chain 1 (SourceParallelWorkerControlProjection.old (start k)) (SourceParallelWorkerControlProjection.old old) (SourceParallelWorkerRefinedFoundation.tasks entry) _ _ Earlier Locked) Later).
Qed.

Definition Created k mid table :=
 created (SourceParallelWorkerStopSuffix.origins mid) (SourceParallelWorkerTaskStore.empty (SourceParallelWorkerClaimMachine.common (start k))) (map SourceParallelWorkerStopDrain.created handles)
   (SourceParallelWorkerTaskStore.state (SourceParallelWorkerClaimMachine.common (start k)) table) /\
 (forall i,In i handles -> table i=Some (SourceParallelWorkerStopDrain.initial sharedId true i)) /\
 (forall i,~In i handles -> table i=None).

Lemma creation k mid :
 SourceParallelWorkerStopSuffix.origins mid=SourceParallelInstallTaskOrigins.ordered sharedId true 0 handles ->
 exists table,Created k mid table.
Proof.
 intro Ordered.
 assert (Member:forall i,In i (seq 0 2) -> In (origin i) (SourceParallelWorkerStopSuffix.origins mid)).
 { rewrite Ordered. change (forall i,In i (seq 0 2) ->
     In (origin i) (SourceParallelInstallTaskOrigins.ordered sharedId true 0 (seq 0 2))).
   rewrite SourceParallelWorkerStopDrain.ordered_seq. intros i At. apply in_map. exact At. }
 exact (SourceParallelWorkerStopDrain.allocate mode fuel pins ds hash parts base gate 2 sharedId true
   (SourceParallelWorkerStopSuffix.origins mid) (SourceParallelWorkerClaimMachine.common (start k)) (seq 0 2) (seq_NoDup 2 0) Member
   (fun _=>None) (fun _ _=>eq_refl)).
Qed.

Definition Joined tStart k total times ms ns flush error entry mid timing runtime after :=
 exists table log,Created k mid table /\ Prefix tStart k total times ms ns flush error entry mid log /\
 table 0=Some (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Loop empty None 0 0)) /\
 table 1=Some (SourceParallelWorkerTaskStore.Working (origin 1) 2 (SourceParallelWorkerTaskStore.Loop empty None 0 0)) /\
 runs (SourceParallelWorkerControlProjection.initial (origin 0)) (log 1) (SourceParallelWorkerControlProjection.endpoint 1 installed) /\
 runs (SourceParallelWorkerControlProjection.initial (origin 1)) (log 2) (SourceParallelWorkerControlProjection.endpoint 1 returned) /\
 SourceParallelSelectedDrain.resumed mid timing 0=Some (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Loop timing None 1 1)) /\
 SourceParallelSelectedDrain.resumed mid timing 1=Some (SourceParallelWorkerTaskStore.Working (origin 1) 2 (SourceParallelWorkerTaskStore.Returning empty 2 1)) /\
 SourceParallelWorkerTaskStore.Round mode fuel pins ds hash parts base gate 2 1 0 true
   (SourceParallelWorkerTaskStore.Loop timing None 1 1) runtime (SourceParallelReadWorkerSelection.events None SourceParallelWorkerStopDrain.search)
   (SourceParallelWorkerTaskStore.Returning timing 1 1) (SourceParallelWorkerTaskStore.runtime after) /\
 runs (SourceParallelWorkerControlProjection.initial (origin 0)) (log 1++finish timing) (tasks timing) /\
 runs (SourceParallelWorkerControlProjection.initial (origin 1)) (log 2) (SourceParallelWorkerTaskStore.control (SourceParallelWorkerTaskStore.Returning empty 2 1)) /\
 SourceParallelWorkerTaskStore.tasks after 0=Some (SourceParallelWorkerTaskStore.Completed (origin 0) (inr timing)) /\
 SourceParallelWorkerTaskStore.tasks after 1=Some (SourceParallelWorkerTaskStore.Completed (origin 1) (inr empty)).

Lemma joined tStart k total times ms ns flush error stopped entry mid result timing runtime after :
 SourceParallelSelectedDrain.Integrated mode fuel pins d hash parts base gate sharedId tStart k stopped entry
   mid result timing runtime after ->
 SourceParallelSelectedDrain.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid ->
 Joined tStart k total times ms ns flush error entry mid timing runtime after.
Proof.
 intros [Registered [Timing [Control [Waited _]]]] External.
 destruct Registered as (Registration & Origins & Worker1 & Worker2 & _).
 destruct Registration as (events & Steps & Own & Ordered & _).
 destruct Waited as (Replies & Reply1 & Reply2 & Read & _).
 destruct (creation k mid (eq_trans Origins Ordered)) as [table Create].
 destruct (prefix _ _ _ _ _ _ _ _ _ _ External) as (log & Trace & Path).
 pose proof (Path 1) as Left. pose proof (Path 2) as Right.
 rewrite Worker1 in Left. rewrite Worker2 in Right.
 change (runs (SourceParallelWorkerControlProjection.initial (origin 0)) (log 1) (SourceParallelWorkerControlProjection.endpoint 1 installed)) in Left.
 change (runs (SourceParallelWorkerControlProjection.initial (origin 1)) (log 2) (SourceParallelWorkerControlProjection.endpoint 1 returned)) in Right.
 exists table,log. split;[exact Create|split;[exact Trace|]].
 destruct Create as [_ [Has _]].
 split;[exact (Has 0 (or_introl eq_refl))|].
 split;[exact (Has 1 (or_intror (or_introl eq_refl)))|].
 split;[exact Left|split;[exact Right|]].
 split.
 - change (match SourceParallelWorkerStopSuffix.tasks mid 1 with
     |Some task=>SourceParallelSelectedDrain.next timing 1 task|None=>None end=
       Some (SourceParallelWorkerTaskStore.Working (origin 0) 1 (SourceParallelWorkerTaskStore.Loop timing None 1 1))).
   rewrite Worker1. reflexivity.
 - split.
   + change (match SourceParallelWorkerStopSuffix.tasks mid 2 with
      |Some task=>SourceParallelSelectedDrain.next timing 2 task|None=>None end=
        Some (SourceParallelWorkerTaskStore.Working (origin 1) 2 (SourceParallelWorkerTaskStore.Returning empty 2 1))).
     rewrite Worker2. reflexivity.
   + split;[exact (SourceParallelSelectedDrain.return_round mode fuel pins d hash parts base gate
       timing runtime (SourceParallelWorkerTaskStore.runtime after) Read)|].
     split;[|exact (conj Right (conj Reply1 Reply2))].
     eapply SourceSchedulerWorkerTrace.append;[exact Left|]. unfold finish,SourceParallelReadWorkerSelection.events,SourceParallelWorkerStopDrain.search.
     eapply SourceSchedulerWorkerTrace.more;[exact Control|].
     eapply SourceSchedulerWorkerTrace.more;[reflexivity|]. eapply SourceSchedulerWorkerTrace.more;[reflexivity|constructor].
Qed.

Theorem history tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped entry mid result runtime after,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 SourceParallelSelectedDrain.Integrated mode fuel pins d hash parts base gate sharedId tStart k stopped entry
   mid result (SourceStats.add empty 0 ts te) runtime after /\
 SourceParallelSelectedDrain.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid /\
 SourcePromiseFineGlobalInvariant.Valid mode fuel pins ds hash parts 1
   (SourceParallelSelectedExact.state (SourceParallelWorkerTaskStore.runtime after)) /\
 SourceParallelSelectedResolve.packet d hash parts result=
   SourcePromiseFineHistory.expected mode fuel pins ds hash parts
     (SourceParallelWorkerStopCleanup.slots (SourceParallelWorkerTaskStore.runtime after)) 0 /\
 Joined tStart k total times ms ns flush error entry mid (SourceStats.add empty 0 ts te) runtime after.
Proof.
 intro Positive.
 destruct (SourceParallelSelectedExact.exact_drain mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error ts te Positive)
   as (stopped & entry & mid & result & runtime & after & RaceRun & Integrated & External &
       Valid & Packet).
 exists stopped,entry,mid,result,runtime,after.
 split;[exact RaceRun|split;[exact Integrated|split;[exact External|]]].
 split;[exact Valid|split;[exact Packet|]].
 exact (joined _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Integrated External).
Qed.
End Program.
End SourceParallelSelectedHistory.
Print Assumptions SourceParallelSelectedHistory.history.
