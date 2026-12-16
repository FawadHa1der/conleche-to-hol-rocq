(** A concrete ParInstall worker schedule. With a singleton input, the
    first worker's cursor reservation leaves the second worker with an
    exhausted block. Both popDeferred calls execute the physical zero
    count read. The second worker reaches the idle lock before drain
    registration and before Main's first fallible heartbeat. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceStats SourceIOEffects
 SourceParallelRefinedNotificationTransport SourceParallelWorkerClaimMachine
 SourceParallelWorkerRefinedFoundation SourceParallelWorkerStopReachable
 SourceParallelWorkerStopRaceCatch SourceParallelInstallSpawnPrefix
 SourceParallelInstallTaskOrigins SourceParallelRuntimeControlledLoop
 SourceParallelRuntimeControlledReport SourceParallelInstallHeartbeat
 SourceParallelPostCommitIO SourcePublishedCommit SourcePromiseReportedProgram
 SourceParallelCallerMachine SourcePromiseSelectedQueuePrimitives
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorAmbientCalls SourceSchedulerDeferredCallerSteps
 SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller
 SourceDeferredCallerProgram SourceDeferredConcurrentRefs SourceSchedulerMutex
 SourceSchedulerLocalCursor SourceSchedulerCursorRecordTicks SourceSchedulerCursorCalls
 SourceTypedRefProtocol SourceTypedRefHistory.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelWorkerStopRaceTwo.
Import SourceParallelRefinedNotificationTransport.

(** Keep each concrete intermediate state shared. A single worker update
    refers to its input more than once in the task and runtime fields. *)
Definition schedule ds hash base gate jobs sharedId noMark s actors (post:W.State->Prop) :=
 exists out, W.Runs ds hash base gate jobs sharedId noMark s actors out /\ post out.

Lemma advance ds hash base gate jobs sharedId noMark s actor mid actors post :
 W.Step ds hash base gate jobs sharedId noMark s actor mid ->
 schedule ds hash base gate jobs sharedId noMark mid actors post ->
 schedule ds hash base gate jobs sharedId noMark s (actor::actors) post.
Proof.
 intros Step (out & Run & Rest). exists out. split; [eapply W.more; [exact Step|exact Run]|exact Rest].
Qed.

Local Ltac name_state :=
 lazymatch goal with
 | |- schedule _ _ _ _ _ _ _ ?mid _ _ =>
   let s:=fresh "state" in set (s:=mid)
 end.

(** Each invocation constructs 19 W.Step proofs. The count and stop
    references are tested by the constructors at the actual scheduler
    state, including the prior worker's completed replies. *)
Local Ltac select_block :=
 eapply advance; [eapply W.search;reflexivity|]; name_state;
 eapply advance; [eapply W.stop_invoke;reflexivity|]; name_state;
 eapply advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.stop_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.stop_reply with (answer:=false);reflexivity|]; name_state;
 eapply advance; [eapply W.pop_enter with (previous:=None);
   [reflexivity|reflexivity|left;reflexivity]|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure; [eapply SourceSchedulerDeferredCallerSteps.read_start|reflexivity]|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.read;reflexivity|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.count_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure;
   [eapply SourceSchedulerDeferredCallerSteps.read; eapply SourceSchedulerCountReadCaller.resume with (value:=0);reflexivity|reflexivity]|]; name_state;
 eapply advance; [eapply W.pop_primitive; [reflexivity|];
   eapply SourcePromiseSelectedQueuePrimitives.command; eapply SourceSchedulerQueueActorCommands.pure; [eapply SourceSchedulerDeferredCallerSteps.read_done;reflexivity|reflexivity]|]; name_state;
 eapply advance; [eapply W.pop_return with (answer:=None);reflexivity|]; name_state;
 eapply advance; [eapply W.cursor_invoke; [reflexivity|apply Nat.le_refl|reflexivity]|]; name_state;
 eapply advance; [eapply W.cursor_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.cursor_tick;reflexivity|]; name_state;
 eapply advance; [eapply W.cursor_reply;reflexivity|]; name_state.

Section Workers.
Variables (d:Declaration) (hash:Name->nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate sharedId:nat) (noMark:bool)
 (tStart k:nat).
Local Notation ds := (d::[]).
Local Notation stride := (Datatypes.S k).
Local Notation initial := (W.initial ds hash base gate 2 stride SourceParallelWorkerStopReachable.idle_programs).
Local Notation history := (W.Runs ds hash base gate 2 sharedId noMark initial).
Local Notation birth := (fun lane => SourceParallelInstallTaskOrigins.origin lane SourceParallelInstallTaskOrigins.Dedicated (SourceParallelInstallTaskOrigins.worker sharedId noMark lane)).
Local Notation first := (W.task (birth 0) (W.CursorSelected SourceStats.empty 0 1 0)).
Local Notation second := (W.task (birth 1) (W.WaitBoundary SourceStats.empty 2 1)).
Local Notation prefix := ([0;0;0;0]++repeat 1 19++repeat 2 20).

Lemma two_workers :
 exists old, history prefix old /\ W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 W.workers old 1=Some first /\ W.workers old 2=Some second /\
 M.owner (R.mutex (R.embed old))=None.
Proof.
 change (schedule ds hash base gate 2 sharedId noMark initial prefix
   (fun old => W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
    W.workers old 1=Some first /\ W.workers old 2=Some second /\
    M.owner (R.mutex (R.embed old))=None)).
   eapply advance; [eapply W.clock with (time:=tStart);reflexivity|]. name_state.
   eapply advance; [eapply W.spawn; [reflexivity|repeat constructor]|]. name_state.
   eapply advance; [eapply W.spawn; [reflexivity|repeat constructor]|]. name_state.
   eapply advance; [eapply W.spawn_done;reflexivity|]. name_state.
   select_block. select_block.
   eapply advance; [eapply W.cursor_saturated;
     [reflexivity|apply Nat.le_refl|apply Nat.le_refl]|].
   eexists. split; [constructor|].
   split; [reflexivity|split; [reflexivity|split;reflexivity]].
Qed.

(** Either WriteStderr or FlushStderr can fail. All arguments are
    input data. No claim, lock, report or shutdown premise is needed. *)
Theorem initialized_fault (mode:CheckMode) (fuel:nat)
 (pins:list NatWfChecks.NatWfChecks.PinSet) (parts total:nat)
 (times:SourceParallelPostCommitIO.Times) (ms ns:nat) (flush:bool) (error:Text) :
 exists old entry failed text out,
 history prefix old /\ W.mainPC old=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 W.workers old 1=Some first /\ W.workers old 2=Some second /\
 R.Runs (R.embed old) [2;2;2] entry /\
 R.mainPC entry=SourceParallelInstallSpawnPrefix.RegisterDrain tStart [0;1] /\
 R.tasks entry 2=Some (R.task (birth 1) (R.Idle SourceStats.empty 2 1 R.LockedStopBegin)) /\
 let start:=SourceParallelInstallSpawnPrefix.countersNew (R.common entry) in
 SourceParallelRuntimeControlledReport.Call 0 ns (SourceParallelInstallHeartbeat.label ds)
   start failed text /\
 SourceParallelRuntimeControlledLoop.Run mode fuel pins ds hash parts base gate 2 0 stride total
   (SourceParallelPostCommitIO.t0 times)
   (SourcePromiseReportedProgram.run mode fuel pins (SourcePublishedCommit.counters ds hash parts) ds)
   start (SourceParallelWorkerStopReachable.first_trace d total (SourceParallelPostCommitIO.t0 times) ms ns flush error text)
   failed [] (Fault error) /\
 SourceParallelWorkerStopRaceCatch.Caught mode fuel pins d [] hash parts base gate 2 sharedId noMark tStart
   entry [0;1] 2 (birth 1) SourceStats.empty 2 1 failed out.
Proof.
 destruct two_workers as (old & Run & Phase & One & Two & Free).
 destruct (SourceParallelWorkerStopRaceCatch.exhausted_fault mode fuel pins d [] hash parts base gate 2 sharedId noMark
   tStart k total times ms ns flush error prefix old [0;1] 2 (birth 1) SourceStats.empty 2 1
   Run Phase Two Free) as (entry & failed & text & out & Result).
 exists old,entry,failed,text,out. split; [exact Run|split; [exact Phase|]].
 split; [exact One|split; [exact Two|exact Result]].
Qed.
End Workers.
End SourceParallelWorkerStopRaceTwo.
Print Assumptions SourceParallelWorkerStopRaceTwo.initialized_fault.
