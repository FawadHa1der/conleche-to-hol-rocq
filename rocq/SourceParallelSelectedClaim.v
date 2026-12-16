(** The worker owning the first cursor block continues through decCount
    and tryTake while the second worker reaches the wait boundary.
    Both references are operated by their real primitive instructions.
    The initial dependency count is derived from the earlier-index
    bound, even with arbitrary declaration, base and gate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopReachable
 SourceParallelWorkerStopRaceCatch SourceParallelInstallSpawnPrefix
 SourceParallelInstallTaskOrigins SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledReport SourceParallelInstallHeartbeat
 SourceParallelPostCommitIO SourcePublishedCommit SourcePromiseReportedProgram
 SourceParallelCallerMachine SourcePromiseSelectedQueuePrimitives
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
 SourcePromiseFineRecordAction SourcePromiseClaimedPhase
 SourcePublicationFrameHistory SourceSchedulerRoutedState SourcePromiseSignalInstruction ExportRoundsSet.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedClaim.
Import SourceParallelRefinedNotificationTransport.

Local Ltac name_state :=
 lazymatch goal with
 | |- SourceParallelWorkerStopRaceTwo.schedule _ _ _ _ _ _ _ ?mid _ _ =>
   let s:=fresh "state" in set (s:=mid)
 end.

(** Each invocation constructs 19 W.Step proofs. The count and stop
    references are tested by the constructors at the actual scheduler
    state, including the prior worker's completed replies. *)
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


Definition held :=
 let r:=SourceInstallPublicationControl.initial Body.Packet in
 let start:=SourceTypedRefProtocol.update (SourceInstallPublicationControl.reference Body.Packet r) 1
   (SourceTypedRefProtocol.WaitingModify (SourceInstallRecordState.take Body.Packet)) in
 let acquired:=SourceTypedRefProtocol.mkState None
   (SourceTypedRefProtocol.replace (SourceTypedRefProtocol.threads start) 1 (SourceTypedRefProtocol.HeldModify (SourceInstallRecordState.take Body.Packet) (SourceInstallRecordState.Free Body.Packet))) in
 SourceInstallPublicationControl.mkState Body.Packet (SourceTypedRefProtocol.mkState (Some (SourceInstallRecordState.Taken Body.Packet))
   (SourceTypedRefProtocol.replace (SourceTypedRefProtocol.threads acquired) 1 (SourceTypedRefProtocol.Returned (inr true)))) (SourceInstallPublicationControl.Held 1) [].

Definition buffer q := SourceSchedulerRoutedState.buffers Body.Packet (SourceSchedulerQueueActorCounterTicks.routing Body.Packet q) 1.
Definition Unused s :=
 SourcePromiseSignalInstruction.wait s=SourceTypedRefProtocol.initial 0 /\
 buffer (Body.scheduler (Fine.body (PS.shared s)))=[].

Definition live_record s :=
 Fine.records (PS.shared s)=[held] /\
 Fine.workers (PS.shared s) 1=SourcePromiseFinePhase.Idle /\ PS.pending s 1=None /\ Unused s.

Lemma owns s : live_record s -> SourcePromiseClaimedPhase.Owns (Fine.records (PS.shared s)) 1 0.
Proof. intros [Array _]. rewrite Array. exists held. split;reflexivity. Qed.

Section Workers.
Variables (d:Declaration) (hash:Name->nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat) (noMark:bool)
 (tStart k:nat).
Local Notation ds := (d::[]).
Local Notation stride := (Datatypes.S k).
Local Notation initial := (W.initial ds hash base gate 2 stride SourceParallelWorkerStopReachable.idle_programs).
Local Notation history := (W.Runs ds hash base gate 2 sharedId noMark).
Local Notation birth := (fun lane => SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated (SourceParallelInstallTaskOrigins.worker sharedId noMark lane)).
Local Notation first := (W.task (birth 0) (W.CursorSelected SourceStats.empty 0 1 0)).
Local Notation second := (W.task (birth 1) (W.WaitBoundary SourceStats.empty 2 1)).
Local Notation prefix := ([0;0;0;0]++repeat 1 19++repeat 2 20).
Local Notation record := (W.task (birth 0) (W.TakeBegin SourceStats.empty None 1 1 0)).
Local Notation installing := (W.task (birth 0) (W.InstallBoundary SourceStats.empty None 1 1 0)).

Definition Before s :=
 W.mainPC s=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\ W.workers s 2=Some second /\
 M.owner (R.mutex (R.embed s))=None /\
 Fine.workers (PS.shared (W.caller s)) 1=SourcePromiseFinePhase.Idle /\ PS.pending (W.caller s) 1=None /\
 W.records s=[SourceInstallPublicationControl.initial Body.Packet] /\ Unused (W.caller s).

Lemma selected :
 exists s, history initial prefix s /\ Before s /\ W.workers s 1=Some first /\
 SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,1) /\
 W.counts s=[SourceSchedulerCounterCells.initial 1].
Proof.
 assert (One:SourceInstallDependencyCounts.value hash base gate ds 0=1).
 { pose proof (SourceInstallDependencyCounts.positive hash base gate ds 0). pose proof (SourceInstallDependencyCounts.bounded hash base gate ds 0). lia. }
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate 2 sharedId noMark initial prefix
   (fun s=>Before s /\ W.workers s 1=Some first /\
     SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,1) /\ W.counts s=[SourceSchedulerCounterCells.initial 1])).
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.clock with (time:=tStart);reflexivity|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.spawn; [reflexivity|repeat constructor]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.spawn; [reflexivity|repeat constructor]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.spawn_done;reflexivity|]. name_state.
 select_block. select_block.
 eapply SourceParallelWorkerStopRaceTwo.advance; [eapply W.cursor_saturated;
   [reflexivity|apply Nat.le_refl|apply Nat.le_refl]|]. name_state.
 eexists. split;[constructor|split].
 - unfold Before. split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|split]]]].
   + reflexivity.
   + split;[|split;reflexivity].
     change (SourceInstallPublicationArray.initial Body.Packet
       (length (SourceDependencyGraph.run hash base gate ds 2))=[SourceInstallPublicationControl.initial Body.Packet]).
     rewrite SourceDependencyGraph.size. reflexivity.
 - split;[reflexivity|split;[reflexivity|]].
   change ([SourceSchedulerCounterCells.initial (SourceInstallDependencyCounts.value hash base gate ds 0)]=[SourceSchedulerCounterCells.initial 1]).
   rewrite One. reflexivity.
Qed.

Lemma count s :
 Before s -> W.workers s 1=Some first ->
 SourceSchedulerLocalCursor.blocks (W.cursor s) 1=(0,1) ->
 W.counts s=[SourceSchedulerCounterCells.initial 1] ->
 exists out, history s [1;1;1;1] out /\ Before out /\ W.workers out 1=Some record.
Proof.
 intros (Main & Other & Free & Idle & Pending & Cells & UnusedNow) Task Block Counts.
 assert (At:nth_error (W.counts s) 0=Some (SourceSchedulerCounterCells.initial 1)) by (rewrite Counts;reflexivity).
 destruct (SourceSchedulerCursorBranches.local 1 (W.cursor s) 0 1 Block (Nat.le_refl 1))
   as [local [Take _]].
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate 2 sharedId noMark s [1;1;1;1]
   (fun out=>Before out /\ W.workers out 1=Some record)).
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.cursor_take with (cell:=SourceSchedulerCounterCells.initial 1);
   [exact Task|apply Nat.le_refl|exact Take|exact At|reflexivity]|]. name_state.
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
 exact (conj Main (conj Other (conj Free (conj Idle (conj Pending (conj Cells UnusedNow)))))).
Qed.

(** A nonpublishing record instruction stutters on the release frames.
    The resulting record array is computed by the primitive itself. *)
Lemma physical scheduler action cell after event :
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet scheduler=[cell] ->
 SourcePromiseFineRecordAction.run action cell=Some (after,event) ->
 (match event with SourceTypedRefProtocol.Swapped _ _ _=>False|_=>True end) ->
 exists next,
 SourcePromiseConcreteRecordStep.run ds hash base gate 2 0 action scheduler=Some next /\
 SourceSchedulerQueueActorPacketOrigin.records Body.Packet next=[after] /\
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
     (SourceSchedulerQueueActorPacketOrigin.records Body.Packet scheduler) 0 after=[after]).
   rewrite Cells. reflexivity.
Qed.

Definition waiting :=
 let cell:=SourceInstallPublicationControl.initial Body.Packet in
 SourceInstallPublicationControl.kept Body.Packet cell (SourceTypedRefProtocol.update (SourceInstallPublicationControl.reference Body.Packet cell) 1
   (SourceTypedRefProtocol.WaitingModify (SourceInstallRecordState.take Body.Packet))).
Definition acquired :=
 SourceInstallPublicationControl.kept Body.Packet waiting (SourceTypedRefProtocol.mkState None
   (SourceTypedRefProtocol.replace (SourceTypedRefProtocol.threads (SourceInstallPublicationControl.reference Body.Packet waiting)) 1
     (SourceTypedRefProtocol.HeldModify (SourceInstallRecordState.take Body.Packet) (SourceInstallRecordState.Free Body.Packet)))).

Lemma claim s : Before s -> W.workers s 1=Some record ->
 exists old,history s [1;1;1;1;1] old /\
 W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 W.workers old 1=Some installing /\ W.workers old 2=Some second /\
 M.owner (R.mutex (R.embed old))=None /\ live_record (W.caller old).
Proof.
 intros (Main & Other & Free & Idle & Pending & Cells & UnusedNow) Task.
 destruct (physical (W.scheduler s) (SourcePromiseFineRecordAction.Claim 1) _ waiting SourceTypedRefProtocol.Silent
   Cells eq_refl I) as (a & Invoke & Invoked & AFree & ABuf).
 destruct (physical a (SourcePromiseFineRecordAction.Tick 1) _ acquired SourceTypedRefProtocol.Silent
   Invoked eq_refl I) as (b & Take & Taken & BFree & BBuf).
 destruct (physical b (SourcePromiseFineRecordAction.Tick 1) _ held
   (SourceTypedRefProtocol.Modify 1 (SourceInstallRecordState.Free Body.Packet) true (SourceInstallRecordState.Taken Body.Packet))
   Taken eq_refl I) as (c & Put & Returned & CFree & CBuf).
 change (SourceParallelWorkerStopRaceTwo.schedule ds hash base gate 2 sharedId noMark s [1;1;1;1;1]
   (fun old=>W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
     W.workers old 1=Some installing /\ W.workers old 2=Some second /\
     M.owner (R.mutex (R.embed old))=None /\ live_record (W.caller old))).
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.invoke;[exact Task|exact Pending|exact Invoke]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.tick;[reflexivity|reflexivity|exact Take]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.tick;[reflexivity|reflexivity|exact Put]|]. name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.reply with (answer:=true) (cell:=held);
   [reflexivity|reflexivity| |reflexivity]|].
 { change (nth_error (SourceSchedulerQueueActorPacketOrigin.records Body.Packet c) 0=Some held).
   rewrite Returned. reflexivity. }
 name_state.
 eapply SourceParallelWorkerStopRaceTwo.advance;[eapply W.consume with (answer:=true);reflexivity|]. name_state.
 eexists. split;[constructor|split;[exact Main|split;[reflexivity|split;[exact Other|]]]].
 split;[exact (eq_trans CFree (eq_trans BFree (eq_trans AFree Free)))|].
 destruct UnusedNow as [Wait Empty].
 exact (conj Returned (conj Idle (conj eq_refl
   (conj Wait (eq_trans CBuf (eq_trans BBuf (eq_trans ABuf Empty))))))).
Qed.

Lemma append s actors mid : history s actors mid ->
 forall later out,history mid later out -> history s (actors++later) out.
Proof.
 intro Run. induction Run as [s|s actor mid actors out First Rest IH];intros later last Tail.
 - exact Tail.
 - cbn [app]. eapply W.more;[exact First|exact (IH later last Tail)].
Qed.

Definition schedule := prefix++[1;1;1;1]++[1;1;1;1;1].

Theorem installed_boundary :
 exists old,history initial schedule old /\ W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 W.workers old 1=Some installing /\ W.workers old 2=Some second /\
 M.owner (R.mutex (R.embed old))=None /\ live_record (W.caller old).
Proof.
 destruct selected as (s & Run & Ready & Task & Block & Counts).
 destruct (count s Ready Task Block Counts) as (mid & Count & Prepared & Taking).
 destruct (claim mid Prepared Taking) as (old & Claim & Facts).
 exists old. split;[|exact Facts]. unfold schedule.
 eapply append;[exact Run|]. eapply append;[exact Count|exact Claim].
Qed.
End Workers.
End SourceParallelSelectedClaim.
Print Assumptions SourceParallelSelectedClaim.installed_boundary.
