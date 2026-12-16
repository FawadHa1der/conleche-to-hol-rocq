(** A matching worker table across the Main-first spawn and stop phases.
    The claim history supplies the exact initial worker PCs, including
    the lane-to-actor assignment. The shutdown rules cannot change a
    worker still at Loop. The typed drain cell is the one retained by
    that same shutdown, including through the promise cleanup. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceLiveCommands
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopCleanup
 SourceParallelWorkerStopSuffix SourceParallelCallerMachine
 SourceParallelWorkerStopCaller SourceParallelWorkerStopDrain
 SourceParallelWorkerStopReachable SourceParallelWorkerStopAcquired
 SourceParallelInstallSpawnPrefix SourceParallelInstallTaskOrigins
 SourceParallelMainStoredDrain SourceParallelTaskReport SourceParallelTaskEffects
 SourceParallelWorkerTaskStore SourceParallelStoredTaskEffects
 SourceParallelRuntimeControlledStopSync SourceParallelRuntimeCleanupTrace
 SourceTypedRefGetCall SourceTypedRefProtocol SourceTypedRefOccupiedGet
 SourceTypedRefReadOnlyValue SourceProcessMain SourceProcessEffects.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerStopStored.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Definition waiting birth:=W.task birth (W.Loop SourceStats.empty None 0 0).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate jobs sharedId:nat)
 (noMark:bool).
Local Notation origin := (SourceParallelWorkerStopDrain.birth sharedId noMark).
Local Notation handles := (seq 0 jobs).
Local Notation steps := (SourceParallelInstallSpawnPrefix.Runs mode fuel pins ds hash parts base gate jobs 0 sharedId noMark).
Local Notation claims := (W.Runs ds hash base gate jobs sharedId noMark).

Definition Allocated s :=
 W.workers s 0=None /\
 forall i,In i (SourceParallelInstallSpawnPrefix.taskList (W.mainPC s)) ->
   W.workers s (Datatypes.S i)=Some (waiting (origin i)).

Lemma main_step s actor after :
 W.Step ds hash base gate jobs sharedId noMark s actor after ->
 actor=0 -> Allocated s -> Allocated after.
Proof.
 intro Run. destruct Run; intros Zero [Free Has];
   try solve [rewrite Zero,Free in H;discriminate].
 - split;[exact Free|intros i Absurd;contradiction].
 - rewrite H in Has. split.
   + cbn [W.workers]. rewrite W.put_other;[exact Free|discriminate].
   + cbn [W.mainPC SourceParallelInstallSpawnPrefix.taskList W.workers]. intros i At.
     destruct (Nat.eq_dec i lane) as [->|Different];[apply W.put_same|].
     rewrite W.put_other by congruence. apply Has.
     apply in_app_or in At. destruct At as [InOld|[Same|Absurd]];
       [exact InOld|congruence|contradiction].
 - rewrite H in Has. exact (conj Free Has).
Qed.

Lemma all_main s actors after :
 claims s actors after -> Forall (fun actor=>actor=0) actors ->
 Allocated s -> Allocated after.
Proof.
 intro Run. induction Run as [s|s actor mid actors after Head Tail IH];intros Main Before.
 - exact Before.
 - inversion Main;subst. apply IH;[assumption|].
   eapply main_step;[exact Head|reflexivity|exact Before].
Qed.

Lemma refined_wait s actor after birth :
 R.Step s actor after ->
 R.tasks s actor=Some (R.embedded_task (waiting birth)) -> False.
Proof.
 intro Run. destruct Run; intro Waiting; rewrite Waiting in H;
   try discriminate; injection H as Eq; subst t;exact H0.
Qed.

Lemma stopped_wait s actor after i birth :
 SS.Step s actor after ->
 SS.tasks s i=Some (R.embedded_task (waiting birth)) ->
 SS.tasks after i=Some (R.embedded_task (waiting birth)).
Proof.
 intro Run. destruct Run as [s raw At Invoke|s raw At Tick|s raw old At Tick|
   s raw At Call|s raw At Call|s raw At Call|s At|s actor out Nonzero Step];
   intro Waiting;try exact Waiting.
 - change (option_map wake_task (SS.tasks s i)=Some (R.embedded_task (waiting birth))).
   rewrite Waiting. reflexivity.
 - change (R.tasks out i=Some (R.embedded_task (waiting birth))).
   destruct (Nat.eq_dec i actor) as [->|Different].
   + exfalso. exact (refined_wait _ _ _ _ Step Waiting).
   + rewrite (R.step_other _ _ _ Step i Different). exact Waiting.
Qed.

Lemma kept s actors after :
 SS.Runs s actors after ->
 SS.drainRef after=SS.drainRef s /\
 forall i birth,SS.tasks s i=Some (R.embedded_task (waiting birth)) ->
   SS.tasks after i=Some (R.embedded_task (waiting birth)).
Proof.
 intro Run. induction Run as [s|s actor mid actors after Head Tail [Ref Tasks]].
 - split;[reflexivity|intros;assumption].
 - destruct (SS.step_resources _ _ _ Head) as (_ & _ & _ & Same & _).
   split;[exact (eq_trans Ref Same)|].
   intros i birth Waiting. apply Tasks. exact (stopped_wait _ _ _ _ _ Head Waiting).
Qed.

Definition Finish (start stopped:C.State W.Value) (old:W.State) tStart written mid code :=
 exists prefix table ticks reference after,
 steps (SourceParallelInstallSpawnPrefix.initial start [] SourceParallelMainStoredDrain.emptyDrain) prefix
   (SourceParallelInstallSpawnPrefix.atEntry (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written)) /\
 (exists writes,SourceParallelInstallSpawnPrefix.own prefix=SourceParallelInstallSpawnPrefix.Nanos tStart::
   SourceParallelInstallSpawnPrefix.created sharedId noMark handles++
   [SourceParallelInstallSpawnPrefix.SpawnLoopEnded;SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]) /\
 SS.drainRef mid=written /\
 G.Call SourceParallelMainStoredDrain.Drain unit 0 written ticks reference (SourceParallelTaskReport.drain handles) /\
 length ticks<=3 /\
 SourceParallelWorkerTaskStore.Runs mode fuel pins ds hash parts base gate jobs sharedId (W.origins old)
   (SourceParallelWorkerTaskStore.empty start) (map SourceParallelWorkerStopDrain.created handles) (SourceParallelWorkerTaskStore.state start table) /\
 (forall i,In i handles ->
   SS.tasks mid (Datatypes.S i)=Some (R.embedded_task (waiting (origin i))) /\
   table i=Some (SourceParallelWorkerStopDrain.initial sharedId noMark i)) /\
 SourceParallelStoredTaskEffects.Runs mode fuel pins ds hash parts base gate jobs sharedId (W.origins old) 0
   (SourceParallelTaskReport.drain handles) (SourceParallelWorkerTaskStore.state stopped table) (map SourceParallelWorkerStopDrain.waited handles) after tt /\
 (forall i,In i handles -> SourceParallelWorkerTaskStore.tasks after i=
   Some (SourceParallelWorkerTaskStore.Completed (origin i) (inr SourceStats.empty))) /\
 SourceParallelWorkerStopDrain.Frame stopped (SourceParallelWorkerTaskStore.runtime after) /\ SourceParallelWorkerStopDrain.Ready (SourceParallelWorkerTaskStore.runtime after) /\
 SourceProcessEffects.Runs (SourceProcessMain.finish code)
   (SourceProcessMain.flushTrace++[(SourceProcessEffects.ReadDrain,inr tt);(SourceProcessEffects.CallDrain,inr tt)]) (SourceProcessEffects.Halted (code mod 256)).

Section Entry.
Variables (stride:nat) (programs:nat->SourceLiveCommands.Program W.Value)
 (old:W.State) (tStart:nat) (committed stopped:C.State W.Value)
 (cleanup:bool) (site:SS.Site).
Local Notation start := (C.initial W.Value ds hash base gate jobs stride programs).
Local Notation initial := (W.initial ds hash base gate jobs stride programs).
Local Notation main := (repeat 0 (Datatypes.S (Datatypes.S jobs))).

Definition Joined code :=
 exists writes written actors mid,
 steps (SourceParallelWorkerStopReachable.projected old) [SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]
   (SourceParallelInstallSpawnPrefix.atEntry (SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written)) /\
 length actors<=8 /\ SS.Runs (SourceParallelWorkerStopCaller.incoming (R.embed old) tStart handles written committed cleanup site) actors mid /\
 SS.site mid=site /\ SS.resolveAll mid=cleanup /\
 SourceParallelRuntimeControlledStopSync.Executed W.Value 0 committed (SS.common mid) /\
 Cleanup mid stopped /\ Effects mid stopped /\
 Finish start stopped old tStart written mid code.

Theorem join prefix code :
 claims initial main old ->
 steps (SourceParallelWorkerStopReachable.projected initial) prefix (SourceParallelWorkerStopReachable.projected old) ->
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart handles ->
 W.common old=start ->
 C.stop W.Value committed=P.initial false ->
 SourceParallelWorkerStopAcquired.Reached mode fuel pins ds hash parts base gate jobs sharedId noMark
   old tStart handles committed cleanup site stopped ->
 Joined code.
Proof.
 intros Claims Prefix Phase Before InitialStop (writes & written & Drain & Worker).
 destruct Worker as (actors & mid & Bound & Run & Site & Tag & Sync & Walk & Safe & Keep & Full).
 set (entry:=SourceParallelInstallSpawnPrefix.entry tStart handles start (W.origins old) written).
 assert (Actual:steps (SourceParallelWorkerStopReachable.projected old) [SourceParallelInstallSpawnPrefix.DrainStored handles writes;SourceParallelInstallSpawnPrefix.CountersAllocated]
     (SourceParallelInstallSpawnPrefix.atEntry entry)).
 { unfold entry,SourceParallelWorkerStopReachable.projected. rewrite Before in Drain |- *. exact Drain. }
 exists writes,written,actors,mid. split;[exact Actual|split;[exact Bound|split;[exact Run|]]].
 split;[exact Site|split;[exact Tag|split;[exact Sync|split;[exact Walk|split;[exact Safe|]]]]].
 pose proof (SourceParallelWorkerStopReachable.append mode fuel pins ds hash parts base gate jobs sharedId noMark
   _ _ _ Prefix _ _ Actual) as Calls.
 destruct (SourceParallelInstallSpawnPrefix.ready mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   start [] SourceParallelMainStoredDrain.emptyDrain _ entry ltac:(constructor) Calls) as [Ordered [_ [_ [Cell _]]]].
 destruct (SourceParallelMainStoredDrain.prefix_history mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   (SourceParallelInstallSpawnPrefix.initial start [] SourceParallelMainStoredDrain.emptyDrain) _ (SourceParallelInstallSpawnPrefix.atEntry entry) Calls eq_refl) as [Good Available].
 destruct (SourceTypedRefOccupiedGet.complete SourceParallelMainStoredDrain.Drain unit 0 written (SourceParallelTaskReport.drain handles)
   Good Cell (Available 0)) as (ticks & reference & Read & Short & Rest).
 pose proof (SourceParallelWorkerStopDrain.ready_after_stop _ _ _ InitialStop Sync Safe) as Ready.
 destruct (SourceParallelWorkerStopDrain.drain mode fuel pins ds hash parts base gate jobs sharedId noMark
   (W.origins old) start stopped Ordered Ready) as
   (table & after & Created & Has & Invoke & Valid & Frame & Replies).
 destruct (SourceParallelMainStoredDrain.stored_finish mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
   start [] _ entry [] written 0 ticks reference (SourceParallelTaskReport.drain handles)
   (SourceParallelWorkerTaskStore.state stopped table) (map SourceParallelWorkerStopDrain.waited handles) after tt code
   Calls (SourceTypedRefReadOnlyValue.done SourceParallelMainStoredDrain.Drain unit written) Read Invoke) as
   (Closure & observations & Handles & Events & Value & Stored & Halt).
 assert (Main:Forall (fun actor=>actor=0) main).
 { apply Forall_forall. intros actor InMain. eapply repeat_spec;exact InMain. }
 assert (Fresh:Allocated initial) by (split;[reflexivity|intros i Absurd;contradiction]).
 destruct (all_main _ _ _ Claims Main Fresh) as [_ Workers].
 rewrite Phase in Workers.
 destruct (kept _ _ _ Run) as [Reference Tasks].
 eexists. exists table,ticks,reference,after. split;[exact Calls|split].
 { exact (SourceParallelInstallSpawnPrefix.ready_order mode fuel pins ds hash parts base gate jobs 0 sharedId noMark
     start [] SourceParallelMainStoredDrain.emptyDrain _ entry ltac:(constructor) Calls). }
 split;[exact Reference|].
 split;[exact Read|split;[exact Short|split;[exact Created|split]]].
 - intros i At. split;[|exact (Has i At)].
   apply Tasks. change (option_map R.embedded_task (W.workers old (Datatypes.S i))=
     Some (R.embedded_task (waiting (origin i)))).
   rewrite (Workers i At). reflexivity.
 - exact (conj Invoke (conj Replies (conj Frame (conj Valid Halt)))).
Qed.
End Entry.
End Program.
End SourceParallelWorkerStopStored.
Print Assumptions SourceParallelWorkerStopStored.join.
