(** Schedule the first worker while Main is still in the spawn loop.
    The remaining jobs are created after this worker owns key zero.
    The first cursor block can span any number of records up to the
    actual source block size. Only its first key is consumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopReachable
 SourceParallelInstallSpawnPrefix SourceParallelWorkerClaimAllocation
 SourceParallelWorkerStopDrain SourceParallelSelectedClaim
 SourceParallelWorkerCleanupInstaller SourcePromiseSelectedQueuePrimitives
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerDeferredCallerSteps
 SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller
 SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceSchedulerMutex
 SourceSchedulerLocalCursor SourceSchedulerCursorRecordTicks SourceSchedulerCursorCalls
 SourceTypedRefProtocol SourceTypedRefHistory SourceParallelWorkerStopRaceTwo
 SourceInstallDependencyCounts SourceDependencyGraph SourceParallelInstallBody
 SourceInstallPublicationArray SourceInstallPublicationControl SourceInstallRecordState
 SourceSchedulerCounterCells SourceSchedulerCounterArrayCalls SourceSchedulerCursorBranches SourceSchedulerGlobalReady
 SourceSchedulerGlobalState SourceSchedulerQueueActorCounterTicks
 SourceSchedulerQueueActorPacketOrigin SourcePromiseConcreteRecordStep
 SourcePromiseCallerScheduler SourcePromiseFinePhase SourcePromiseFineSchedulerExecution
 SourcePromiseFineRecordAction ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelWorkerEarlyClaim.
Import SourceParallelRefinedNotificationTransport SourceParallelSelectedClaim.

Local Ltac name_state :=
 lazymatch goal with
 | |- SourceParallelWorkerStopRaceTwo.schedule _ _ _ _ _ _ _ ?mid _ _ =>
   let s:=fresh "state" in set (s:=mid)
 end.

(** The first selection takes 19 worker instructions, including the
    stop read, queue read and cursor reservation. *)
Local Ltac select_block :=
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.search;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.stop_invoke;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.stop_reply with (answer:=false);reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_enter with (previous:=None);
   [reflexivity|reflexivity|left;reflexivity]|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure; [eapply SourceSchedulerDeferredCallerSteps.read_start|reflexivity]|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.read;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure;
   [eapply SourceSchedulerDeferredCallerSteps.read; eapply SourceSchedulerCountReadCaller.resume with (value:=0);reflexivity|reflexivity]|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure; [eapply SourceSchedulerDeferredCallerSteps.read_done;reflexivity|reflexivity]|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.pop_return with (answer:=None);reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.cursor_invoke; [reflexivity|apply Nat.le_refl|reflexivity]|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.cursor_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.cursor_tick;reflexivity|]; name_state;
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.cursor_reply;reflexivity|]; name_state.


Definition high n:=SourceSchedulerCursorCalls.next n 0.
Definition worker n i:=match i with
 |0=>W.InstallBoundary SourceStats.empty None 1 (high n) 0
 |_=>W.Loop SourceStats.empty None 0 0
 end.
Definition untouched count:=repeat (SourceInstallPublicationControl.initial Body.Packet) count.
Definition prefix:=[0;0]++repeat 1 19.
Definition schedule others:=prefix++[1;1;1;1]++[1;1;1;1;1]++repeat 0 (Datatypes.S others).

Section Workers.
Variables (d:Declaration) (rest:list Declaration) (hash:Name->nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate others sharedId:nat) (noMark:bool)
 (tStart k:nat).
Local Notation ds := (d::rest).
Local Notation jobs := (Datatypes.S others).
Local Notation stride := (Datatypes.S k).
Local Notation hi := (high (length ds)).
Local Notation cells := (untouched (length rest)).
Local Notation initial := (W.initial ds hash base gate jobs stride SourceParallelWorkerStopReachable.idle_programs).
Local Notation history := (W.Runs ds hash base gate jobs sharedId noMark).
Local Notation birth := (SourceParallelWorkerStopDrain.birth sharedId noMark).
Local Notation first := (W.task (birth 0) (W.CursorSelected SourceStats.empty 0 hi 0)).
Local Notation record := (W.task (birth 0) (W.TakeBegin SourceStats.empty None 1 hi 0)).
Local Notation firstSpawn := (SourceParallelInstallSpawnPrefix.Spawning tStart 1 [0]).
Local Notation stopFalse := (fun s=>SourceTypedRefProtocol.cell (C.stop W.Value (W.common s))=Some false).

Definition BeforeTake s :=
 W.mainPC s=firstSpawn /\ stopFalse s /\ M.owner (R.mutex (R.embed s))=None /\
 Fine.workers (PS.shared (W.caller s)) 1=SourcePromiseFinePhase.Idle /\ PS.pending (W.caller s) 1=None /\
 W.records s=SourceInstallPublicationControl.initial Body.Packet::cells /\ Unused (W.caller s).

Definition Pending s lane :=
 W.mainPC s=SourceParallelInstallSpawnPrefix.Spawning tStart lane (seq 0 lane) /\
 stopFalse s /\ M.owner (R.mutex (R.embed s))=None /\
 SourceParallelWorkerCleanupInstaller.Holding (W.caller s) cells /\
 forall i,i<lane -> W.workers s (Datatypes.S i)=Some (W.task (birth i) (worker (length ds) i)).

Lemma selected_first :
 exists s, history initial prefix s /\ BeforeTake s /\ W.workers s 1=Some first /\
 SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,hi) /\
 nth_error (W.counts s) 0=Some (SourceSchedulerCounterCells.initial 1).
Proof.
 assert (One:SourceInstallDependencyCounts.value hash base gate ds 0=1).
 { pose proof (SourceInstallDependencyCounts.positive hash base gate ds 0).
   pose proof (SourceInstallDependencyCounts.bounded hash base gate ds 0). lia. }
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate jobs sharedId noMark initial prefix
   (fun s=>BeforeTake s /\ W.workers s 1=Some first /\
     SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,hi) /\
     nth_error (W.counts s) 0=Some (SourceSchedulerCounterCells.initial 1))).
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.clock with (time:=tStart);reflexivity|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.spawn; [reflexivity|apply Nat.lt_0_succ]|]. name_state.
 select_block.
 eexists. split;[constructor|split].
 - unfold BeforeTake. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
   + reflexivity.
   + split;[|split;reflexivity].
     change (SourceInstallPublicationArray.initial Body.Packet
       (length (SourceDependencyGraph.run hash base gate ds jobs))=SourceInstallPublicationControl.initial Body.Packet::cells).
     rewrite SourceDependencyGraph.size. reflexivity.
 - split;[reflexivity|split;[reflexivity|]].
   change (Some (SourceSchedulerCounterCells.initial (SourceInstallDependencyCounts.value hash base gate ds 0))=
     Some (SourceSchedulerCounterCells.initial 1)).
   rewrite One. reflexivity.
Qed.

Lemma count_first s :
 BeforeTake s -> W.workers s 1=Some first ->
 SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,hi) ->
 nth_error (W.counts s) 0=Some (SourceSchedulerCounterCells.initial 1) ->
 exists out, history s [1;1;1;1] out /\ BeforeTake out /\ W.workers out 1=Some record.
Proof.
 intros (Main & Closed & Free & Idle & Pending & Cells & UnusedNow) Task Block At.
 assert (Inside:0<length ds) by (cbn;lia).
 destruct (SourceSchedulerCursorBranches.local 1 (W.cursor s) 0 hi Block (SourceSchedulerCursorCalls.advances _ _ Inside))
   as [local [Take _]].
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate jobs sharedId noMark s [1;1;1;1]
   (fun out=>BeforeTake out /\ W.workers out 1=Some record)).
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.cursor_take with (cell:=SourceSchedulerCounterCells.initial 1);
   [exact Task|exact Inside|exact Take|exact At|reflexivity]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.count_tick;
   [reflexivity|eapply SourceSchedulerCounterArrayCalls.same;
      exact At|reflexivity]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.count_tick;
   [reflexivity|do 2 eapply SourceSchedulerCounterArrayCalls.same;
      exact At|reflexivity]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.count_reply with (answer:=true);
   [reflexivity|do 3 eapply SourceSchedulerCounterArrayCalls.same;
      exact At|reflexivity]|]. name_state.
 eexists. split;[constructor|split;[|reflexivity]].
 exact (conj Main (conj Closed (conj Free (conj Idle (conj Pending (conj Cells UnusedNow)))))).
Qed.

(** A nonpublishing record instruction stutters on the release frames.
    The resulting record array is computed by the primitive itself. *)
Lemma physical_first scheduler action cell after event :
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet scheduler=(cell::cells) ->
 SourcePromiseFineRecordAction.run action cell=Some (after,event) ->
 (match event with SourceTypedRefProtocol.Swapped _ _ _=>False|_=>True end) ->
 exists next,
 SourcePromiseConcreteRecordStep.run ds hash base gate jobs 0 action scheduler=Some next /\
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet next=(after::cells) /\
 M.owner (SourceSchedulerQueueActorMutexProtocol.mutex Body.Packet
   (Q.shared Body.Packet next))=
 M.owner (SourceSchedulerQueueActorMutexProtocol.mutex Body.Packet
   (Q.shared Body.Packet scheduler)) /\
 buffer next=buffer scheduler.
Proof.
 intros Cells Call Quiet.
 set (frames:=SourceSchedulerGlobalState.frames Body.Packet (SourceSchedulerQueueActorCounterTicks.scheduler Body.Packet scheduler)).
 exists (SourcePromiseConcreteRecordStep.installed scheduler 0 after event frames).
 split.
 - unfold SourcePromiseConcreteRecordStep.run. rewrite Cells. cbn [nth_error]. rewrite Call.
   destruct event;[reflexivity|reflexivity|reflexivity|contradiction].
 - split;[|split;reflexivity].
   change (ExportRoundsSet.set (SourceInstallPublicationControl.State Body.Packet)
     (SourceSchedulerQueueActorPacketOrigin.records Body.Packet scheduler) 0 after=(after::cells)).
   rewrite Cells. reflexivity.
Qed.

Lemma claim_first s : BeforeTake s -> W.workers s 1=Some record ->
 exists old,history s [1;1;1;1;1] old /\
 Pending old 1.
Proof.
 intros (Main & Closed & Free & Idle & Clear & Cells & UnusedNow) Task.
 destruct (physical_first (W.scheduler s) (SourcePromiseFineRecordAction.Claim 1) _ waiting SourceTypedRefProtocol.Silent
   Cells eq_refl I) as (a & Invoke & Invoked & AFree & ABuf).
 destruct (physical_first a (SourcePromiseFineRecordAction.Tick 1) _ acquired SourceTypedRefProtocol.Silent
   Invoked eq_refl I) as (b & Take & Taken & BFree & BBuf).
 destruct (physical_first b (SourcePromiseFineRecordAction.Tick 1) _ held
   (SourceTypedRefProtocol.Modify 1 (SourceInstallRecordState.Free Body.Packet) true (SourceInstallRecordState.Taken Body.Packet))
   Taken eq_refl I) as (c & Put & Returned & CFree & CBuf).
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate jobs sharedId noMark s [1;1;1;1;1]
   (fun old=>Pending old 1)).
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.invoke;[exact Task|exact Clear|exact Invoke]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.tick;[reflexivity|reflexivity|exact Take]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.tick;[reflexivity|reflexivity|exact Put]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.reply with (answer:=true) (cell:=held);
   [reflexivity|reflexivity| |reflexivity]|].
 { change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet c) 0=Some held).
   rewrite Returned. reflexivity. }
 name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.consume with (answer:=true);reflexivity|]. name_state.
 eexists. split;[constructor|split;[exact Main|split;[exact Closed|]]].
 split;[exact (eq_trans CFree (eq_trans BFree (eq_trans AFree Free)))|].
 split;[|intros [|i] Less;[reflexivity|lia]].
 destruct UnusedNow as [Wait Empty].
 exact (conj Returned (conj Idle (conj eq_refl
   (conj Wait (eq_trans CBuf (eq_trans BBuf (eq_trans ABuf Empty))))))).
Qed.

Lemma join s actors mid : history s actors mid ->
 forall later out,history mid later out -> history s (actors++later) out.
Proof.
 intro Run. induction Run as [s|s actor mid actors out First Rest IH];intros later last Tail.
 - exact Tail.
 - cbn [app]. eapply W.more;[exact First|exact (IH later last Tail)].
Qed.

Lemma remaining n : forall s lane, lane+n=jobs -> 0<lane -> Pending s lane ->
 exists old,history s (repeat 0 (Datatypes.S n)) old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart (seq 0 jobs) /\
 stopFalse old /\ M.owner (R.mutex (R.embed old))=None /\
 SourceParallelWorkerCleanupInstaller.Holding (W.caller old) cells /\
 forall i,i<jobs -> W.workers old (Datatypes.S i)=Some (W.task (birth i) (worker (length ds) i)).
Proof.
 induction n as [|n IH];intros s lane Count Nonzero (Phase & Closed & Free & Held & Workers).
 - assert (Equal:lane=jobs) by lia. subst lane. eexists.
   split;[eapply W.more;[eapply W.spawn_done;exact Phase|constructor]|].
   exact (conj eq_refl (conj Closed (conj Free (conj Held Workers)))).
 - assert (Inside:lane<jobs) by lia.
   assert (Next:exists mid,W.Step ds hash base gate jobs sharedId noMark s 0 mid /\
     Pending mid (Datatypes.S lane)).
   { eexists. split;[eapply W.spawn;[exact Phase|exact Inside]|].
     split;[rewrite SourceParallelWorkerClaimAllocation.sequence_snoc;reflexivity|].
     split;[exact Closed|split;[exact Free|split;[exact Held|]]].
     intros i Bound. cbn [W.workers]. destruct (Nat.eq_dec i lane) as [->|Other].
     - rewrite W.put_same. destruct lane;[lia|reflexivity].
     - rewrite W.put_other by congruence. exact (Workers i ltac:(lia)). }
   destruct Next as [mid [Step Ready]].
   destruct (IH mid (Datatypes.S lane) ltac:(lia) ltac:(lia) Ready) as [old [Path Final]].
   exists old. split;[eapply W.more;[exact Step|exact Path]|exact Final].
Qed.

Theorem reached :
 exists old,history initial (schedule others) old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart (seq 0 jobs) /\
 stopFalse old /\ M.owner (R.mutex (R.embed old))=None /\
 SourceParallelWorkerCleanupInstaller.Holding (W.caller old) cells /\
 forall i,i<jobs -> W.workers old (Datatypes.S i)=Some (W.task (birth i) (worker (length ds) i)).
Proof.
 destruct selected_first as (s & Select & Before & Task & Blocks & Count).
 destruct (count_first s Before Task Blocks Count) as (t & Counted & UnusedNow & At).
 destruct (claim_first t UnusedNow At) as (mid & Claimed & Ready).
 destruct (remaining others mid 1 eq_refl (Nat.le_refl 1) Ready) as [old [Created Final]].
 exists old. split;[|exact Final].
 exact (join _ _ _ Select _ _ (join _ _ _ Counted _ _ (join _ _ _ Claimed _ _ Created))).
Qed.
End Workers.
End SourceParallelWorkerEarlyClaim.
Print Assumptions SourceParallelWorkerEarlyClaim.reached.
