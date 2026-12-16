(** An initialized fault execution for arbitrary positive job count and
    nonempty declaration list whose release row at zero is empty. The
    first task wins tryTake before the rest are spawned. Main resolves
    all promises before that task resumes. The timed installation
    publishes its own packet, retains no key, and joins the other tasks
    in the drain. No installer, stop, task history or reply is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Sorting.Permutation micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelWorkerEarlyClaim SourceParallelWorkerCleanupInstaller
 SourceParallelWorkerEarlyFault SourceParallelWorkerInstallDrain
 SourceParallelWorkerRegisteredHistory SourceParallelWorkerStopDrain
 SourceParallelWorkerStopCleanup SourceParallelRefinedNotificationTransport
 SourceParallelRefinedQueueCountInvariant SourceParallelSelectedPublish
 SourceParallelSelectedResolve SourceParallelPostCommitIO SourceDependencyGraph
 SourceSchedulerQueueActorState SourceInstallDependencyCounts
 SourceInstallRecordDependencies SourceInstallChunkInitialization.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerEarlyDrain.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Import SourceParallelWorkerInstallDrain.
Local Notation caller := (C.caller W.Value).
Local Notation scheduler := SourceParallelSelectedPublish.scheduler.

Section Schedule.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (rest:list Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate others sharedId:nat)
 (tStart k total:nat) (times:SourceParallelPostCommitIO.Times)
 (ms ns:nat) (flush:bool) (error:Text) (ts te:nat).
Local Notation ds := (d::rest).
Local Notation jobs := (Datatypes.S others).
Local Notation handles := (seq 0 jobs).
Local Notation cells := (SourceParallelWorkerEarlyClaim.untouched (length rest)).
Local Notation birth := (SourceParallelWorkerStopDrain.birth sharedId true).
Local Notation pc := (SourceParallelWorkerEarlyClaim.worker (length ds)).
Local Notation caught := (SourceParallelWorkerEarlyFault.Caught mode fuel pins d rest hash parts base gate
 others sharedId tStart k total times ms ns flush error).
Local Notation finishedBody := (SourceParallelWorkerCleanupInstaller.Completed mode fuel pins d rest hash parts base gate jobs).
Local Notation packet := (SourceParallelWorkerCleanupInstaller.packet_for d rest hash parts).
Local Notation bodies := (Bodies mode fuel pins ds hash parts base gate jobs).
Local Notation ended := (Drained mode fuel pins ds hash parts base gate jobs sharedId).

Definition actions result i:=match i with
 |0=>Install SourceStats.empty None 1 (SourceParallelWorkerEarlyClaim.high (length ds)) 0 ts te (packet result)
 |_=>Unchanged (SourceParallelWorkerRegisteredHistory.position true SourceStats.empty 0 0)
 end.

Lemma peers result target n : forall first,
 bodies (actions result) (seq (Datatypes.S first) n) target target.
Proof.
 induction n as [|n IH];intro first.
 - constructor.
 - cbn [seq]. eapply more with (mid:=target);[reflexivity|apply IH].
Qed.

Lemma fit mid out :
 SS.Valid hash base gate ds jobs mid -> Effects mid out ->
 SS.tasks mid 1=Some (R.task (birth 0) (R.Legacy (pc 0))) ->
 SourceSchedulerQueueActorState.Valid Body.Packet hash base gate ds jobs (scheduler (caller out)) /\
 SourceSchedulerQueueActorState.Quiet Body.Packet (scheduler (caller out)) /\
 SourceParallelSelectedPublish.returned (scheduler (caller out)).
Proof.
 intros [[Absent [[Valid [Quiet _]] [Workers _]]] _] EffectsNow First.
 rewrite (CT.frame W.Value _ _ (proj1 EffectsNow)).
 split;[exact Valid|split;[exact Quiet|]].
 exact (SourceParallelRefinedQueueCountInvariant.task_at (SS.view mid) 1 _ First
   (Workers 1 ltac:(discriminate))).
Qed.

Definition Execution := exists old failed mid log out result target,
 caught old failed mid log out /\
 finishedBody (caller out) cells result target /\
 ended (actions result) handles mid log out target /\
 Q.stored D.Slot (SourceParallelSelectedResolve.ignored result)=Some (Some D.empty).

Theorem early_fault :
 0<parts -> nth_error (SourceDependencyGraph.run hash base gate ds jobs) 0=Some [] -> Execution.
Proof.
 intros Positive Row.
 destruct (SourceParallelWorkerEarlyFault.reached mode fuel pins d rest hash parts base gate
   others sharedId tStart k total times ms ns flush error)
   as (old & failed & mid & log & out & Caught).
 pose proof Caught as Initial.
 destruct Initial as (Run & text & visits & Report & Loop & Register & Stop & History &
   Physical & Valid & Walk & EffectsNow & SerialNow & Ready & Held & Workers).
 destruct (fit mid out Valid EffectsNow (Workers 0 (Nat.lt_0_succ others)))
   as (Queue & Quiet & Returned).
 destruct (SourceParallelWorkerCleanupInstaller.complete mode fuel pins d rest hash parts base gate jobs
   (caller out) cells Positive Row Held (SourceParallelWorkerCleanupInstaller.winner_many _ _ SerialNow)
   Queue Quiet Returned) as (result & target & Completed).
 destruct (SourceParallelWorkerCleanupInstaller.ticket d rest hash base gate jobs (caller out) cells Queue Held)
   as [Array Owned].
 exists old,failed,mid,log,out,result,target.
 split;[exact Caught|split;[exact Completed|split;[|reflexivity]]].
 eapply drain;[exact History|exact Valid|exact Walk| |exact Ready|apply Permutation_refl|].
 - intros i At. apply in_seq in At. exists (birth i).
   specialize (Workers i ltac:(lia)). destruct i;exact Workers.
 - eapply more with (mid:=target).
   + exact (conj Array (conj Owned (proj1 Completed))).
   + exact (peers result target others 0).
Qed.
End Schedule.

(** Gate zero excludes incoming dependency on record zero at every
    later key. This proof uses the actual reverse graph. *)
Lemma isolated d rest hash base jobs :
 nth_error (SourceDependencyGraph.run hash base 0 (d::rest) jobs) 0=Some [].
Proof.
 destruct (SourceDependencyGraph.source hash base 0 (d::rest) jobs 0
   (Nat.lt_0_succ (length rest))) as (row & At & _ & _ & _ & Edge).
 destruct row as [|key tail];[exact At|].
 destruct (proj1 (Edge key) (or_introl eq_refl)) as [_ Member].
 change (In 0 (SourceInstallDependencyCounts.dependencies hash base 0 (d::rest) key)) in Member.
 unfold SourceInstallDependencyCounts.dependencies in Member.
 destruct (nth_error (d::rest) key) as [decl|];[|contradiction].
 pose proof (SourceInstallRecordDependencies.earlier hash base 0 key decl) as Earlier.
 rewrite Forall_forall in Earlier. specialize (Earlier 0 Member). lia.
Qed.

Corollary zero_gate mode fuel pins d rest hash base others sharedId
 tStart k total times ms ns flush error ts te :
 Execution mode fuel pins d rest hash (SourceInstallChunkInitialization.parts (Datatypes.S others))
   base 0 others sharedId tStart k total times ms ns flush error ts te.
Proof.
 apply early_fault;[apply SourceInstallChunkInitialization.parts_positive|apply isolated].
Qed.
End SourceParallelWorkerEarlyDrain.
Print Assumptions SourceParallelWorkerEarlyDrain.zero_gate.
