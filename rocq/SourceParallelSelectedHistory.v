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
Module W:=SourceParallelWorkerClaimMachine.
Module R:=SourceParallelWorkerRefinedFoundation.
Module O:=SourceParallelInstallTaskOrigins.
Module SC:=SourceParallelWorkerStopCaller.
Module SD:=SourceParallelWorkerStopDrain.
Module SS:=SourceParallelWorkerStopSuffix.
Module SR:=SourceParallelWorkerStopReachable.
Module SP:=SourceParallelInstallSpawnPrefix.
Module T:=SourceParallelWorkerTaskStore.
Module WS:=SourceParallelReadWorkerSelection.
Module WC:=SourceSchedulerWorkerControl.
Module WT:=SourceSchedulerWorkerTrace.
Module P:=SourceParallelWorkerControlProjection.
Module Race:=SourceParallelSelectedStopped.
Module D:=SourceParallelSelectedDrain.
Module X:=SourceParallelSelectedExact.
Local Notation stats := SourceStats.WStats.
Local Notation empty := SourceStats.empty.
Local Notation schedule := SourceParallelSelectedClaim.schedule.
Local Notation handles := ([0;1]).
Local Notation tasks := (fun t=>T.control (T.Returning t 1 1)).
Local Notation runs := (WT.Runs stats 1).
Definition finish timing := WC.Installed stats None timing :: WS.events None SD.search.

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat).
Local Notation ds := (d::[]).
Local Notation origin := (SD.birth sharedId true).
Local Notation start := (fun k=>W.initial ds hash base gate 2 (Datatypes.S k) SR.idle_programs).
Local Notation first := (W.Step ds hash base gate 2 sharedId true).
Local Notation created := (T.Runs mode fuel pins ds hash parts base gate 2 sharedId).
Local Notation installed := (Race.installing (origin 0)).
Local Notation returned := (R.task (origin 1) (R.Legacy (W.Returning empty 2 1))).
Local Notation incoming := (fun entry tStart mid failed=>
 SC.incoming entry tStart handles (SS.drainRef mid) failed true SS.ExceptionalStop).

Definition Prefix tStart k total times ms ns flush error entry mid log :=
 let counters:=SP.countersNew (R.common entry) in
 let t0:=SourceParallelPostCommitIO.t0 times in
 let program:=SourcePromiseReportedProgram.run mode fuel pins
   (SourcePublishedCommit.counters ds hash parts) ds in
 exists old failed text actors early lock shutdown,
 P.Capture first P.old (start k) schedule early old /\
 W.mainPC old=SP.RegisterDrain tStart handles /\
 P.Capture R.Step R.tasks (R.embed old) [2;2;2] lock entry /\
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   counters failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 (Datatypes.S k) total
   t0 program counters (SR.first_trace d total t0 ms ns flush error text) failed [] (Fault error) /\
 P.Capture SS.Step SS.tasks (incoming entry tStart mid failed) actors shutdown mid /\
 log=P.plus (P.plus early lock) shutdown /\
 P.Aligned 1 (P.old (start k)) early (P.old old) /\
 P.Aligned 1 (P.old old) lock (R.tasks entry) /\
 P.Aligned 1 (R.tasks entry) shutdown (SS.tasks mid).

Lemma prefix tStart k total times ms ns flush error entry mid :
 D.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid ->
 exists log,Prefix tStart k total times ms ns flush error entry mid log /\
   P.Aligned 1 (P.old (start k)) log (SS.tasks mid).
Proof.
 intros (old & failed & text & actors & Run & Main & Lock & At & Stop & Report & Loop & _).
 assert (Vacant:SourceParallelWorkerClaimAllocation.Future (start k))
   by (intro observer;reflexivity).
 destruct (P.old_trace ds hash base gate 2 sharedId true _ _ _ Run Vacant)
   as (early & Spawn & Earlier).
 destruct (P.refined_trace 1 _ _ _ Lock) as (lock & Acquire & Locked).
 destruct (P.stop_trace 1 _ _ _ Stop) as (shutdown & Steps & Later).
 exists (P.plus (P.plus early lock) shutdown). split.
 - exists old,failed,text,actors,early,lock,shutdown.
   split;[exact Spawn|split;[exact Main|split;[exact Acquire|]]].
   split;[exact Report|split;[exact Loop|split;[exact Steps|]]].
   split;[reflexivity|exact (conj Earlier (conj Locked Later))].
 - exact (P.chain 1 (P.old (start k)) (R.tasks entry) (SS.tasks mid) _ _
     (P.chain 1 (P.old (start k)) (P.old old) (R.tasks entry) _ _ Earlier Locked) Later).
Qed.

Definition Created k mid table :=
 created (SS.origins mid) (T.empty (W.common (start k))) (map SD.created handles)
   (T.state (W.common (start k)) table) /\
 (forall i,In i handles -> table i=Some (SD.initial sharedId true i)) /\
 (forall i,~In i handles -> table i=None).

Lemma creation k mid :
 SS.origins mid=O.ordered sharedId true 0 handles ->
 exists table,Created k mid table.
Proof.
 intro Ordered.
 assert (Member:forall i,In i (seq 0 2) -> In (origin i) (SS.origins mid)).
 { rewrite Ordered. change (forall i,In i (seq 0 2) ->
     In (origin i) (O.ordered sharedId true 0 (seq 0 2))).
   rewrite SD.ordered_seq. intros i At. apply in_map. exact At. }
 exact (SD.allocate mode fuel pins ds hash parts base gate 2 sharedId true
   (SS.origins mid) (W.common (start k)) (seq 0 2) (seq_NoDup 2 0) Member
   (fun _=>None) (fun _ _=>eq_refl)).
Qed.

Definition Joined tStart k total times ms ns flush error entry mid timing runtime after :=
 exists table log,Created k mid table /\ Prefix tStart k total times ms ns flush error entry mid log /\
 table 0=Some (T.Working (origin 0) 1 (T.Loop empty None 0 0)) /\
 table 1=Some (T.Working (origin 1) 2 (T.Loop empty None 0 0)) /\
 runs (P.initial (origin 0)) (log 1) (P.endpoint 1 installed) /\
 runs (P.initial (origin 1)) (log 2) (P.endpoint 1 returned) /\
 D.resumed mid timing 0=Some (T.Working (origin 0) 1 (T.Loop timing None 1 1)) /\
 D.resumed mid timing 1=Some (T.Working (origin 1) 2 (T.Returning empty 2 1)) /\
 T.Round mode fuel pins ds hash parts base gate 2 1 0 true
   (T.Loop timing None 1 1) runtime (WS.events None SD.search)
   (T.Returning timing 1 1) (T.runtime after) /\
 runs (P.initial (origin 0)) (log 1++finish timing) (tasks timing) /\
 runs (P.initial (origin 1)) (log 2) (T.control (T.Returning empty 2 1)) /\
 T.tasks after 0=Some (T.Completed (origin 0) (inr timing)) /\
 T.tasks after 1=Some (T.Completed (origin 1) (inr empty)).

Lemma joined tStart k total times ms ns flush error stopped entry mid result timing runtime after :
 D.Integrated mode fuel pins d hash parts base gate sharedId tStart k stopped entry
   mid result timing runtime after ->
 D.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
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
 change (runs (P.initial (origin 0)) (log 1) (P.endpoint 1 installed)) in Left.
 change (runs (P.initial (origin 1)) (log 2) (P.endpoint 1 returned)) in Right.
 exists table,log. split;[exact Create|split;[exact Trace|]].
 destruct Create as [_ [Has _]].
 split;[exact (Has 0 (or_introl eq_refl))|].
 split;[exact (Has 1 (or_intror (or_introl eq_refl)))|].
 split;[exact Left|split;[exact Right|]].
 split.
 - change (match SS.tasks mid 1 with
     |Some task=>D.next timing 1 task|None=>None end=
       Some (T.Working (origin 0) 1 (T.Loop timing None 1 1))).
   rewrite Worker1. reflexivity.
 - split.
   + change (match SS.tasks mid 2 with
      |Some task=>D.next timing 2 task|None=>None end=
        Some (T.Working (origin 1) 2 (T.Returning empty 2 1))).
     rewrite Worker2. reflexivity.
   + split;[exact (D.return_round mode fuel pins d hash parts base gate
       timing runtime (T.runtime after) Read)|].
     split;[|exact (conj Right (conj Reply1 Reply2))].
     eapply WT.append;[exact Left|]. unfold finish,WS.events,SD.search.
     eapply WT.more;[exact Control|].
     eapply WT.more;[reflexivity|]. eapply WT.more;[reflexivity|constructor].
Qed.

Theorem history tStart k total times ms ns flush error ts te :
 0<parts -> exists stopped entry mid result runtime after,
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 D.Integrated mode fuel pins d hash parts base gate sharedId tStart k stopped entry
   mid result (SourceStats.add empty 0 ts te) runtime after /\
 D.External mode fuel pins d hash parts base gate sharedId tStart k total times ms ns
   flush error entry mid /\
 SourcePromiseFineGlobalInvariant.Valid mode fuel pins ds hash parts 1
   (X.state (T.runtime after)) /\
 SourceParallelSelectedResolve.packet d hash parts result=
   SourcePromiseFineHistory.expected mode fuel pins ds hash parts
     (SourceParallelWorkerStopCleanup.slots (T.runtime after)) 0 /\
 Joined tStart k total times ms ns flush error entry mid (SourceStats.add empty 0 ts te) runtime after.
Proof.
 intro Positive.
 destruct (X.exact_drain mode fuel pins d hash parts base gate sharedId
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
