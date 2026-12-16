(** Complete the selected installer after exceptional cleanup.  Reading
    commitWait returns zero, so the worker skips the commit mutex.
    The singleton graph activates an empty row. Its collected-release
    program returns None without touching any counter or queue record. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourceIOEffects
 SourceParallelSelectedClaim SourceParallelSelectedStopped SourceParallelSelectedResolve
 SourceParallelSelectedPublish SourceParallelRefinedNotificationTransport
 SourceParallelWorkerClaimMachine SourceParallelWorkerStopCleanup
 SourceParallelCallerMachine SourceParallelInstallBody SourceParallelPostCommitIO
 SourceParallelRuntimeCleanupTrace SourceParallelRuntimeControlledInstall
 SourceParallelRuntimeMachine SourcePromiseCallerScheduler SourcePromiseFinePhase
 SourcePromiseFineSchedulerExecution SourcePromiseSignalInstruction
 SourcePromiseCallerReleaseControlled SourcePromiseCallerPhysical
 SourcePromiseInstallerControlled SourcePromiseInstallerControlledTail
 SourcePromiseClaimAcquired SourcePromiseCallerAmbient SourcePromiseSlotProgram
 SourceSchedulerReleaseControl SourceSchedulerQueueActorCallEntry
 SourceSchedulerQueueActorState SourceSchedulerQueueActorAmbientCalls
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState
 SourceSchedulerReleaseTraversal SourceReleaseFrameLifecycle
 SourceTypedRefProtocol SourceTypedRefHistory SourceDeferredCallerProgram.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceParallelSelectedRelease.
Import SourceParallelRefinedNotificationTransport SourceParallelWorkerStopCleanup.
Local Notation scheduler := SourceParallelSelectedPublish.scheduler.
Local Notation caller := (C.caller W.Value).

Definition asked := P.update (@P.initial nat unit 0) 1 P.WaitingGet.
Definition taken := P.mkState None (P.replace (P.threads asked) 1 (P.HeldGet 0 false)).
Definition read := P.update taken 1 (P.HeldGet 0 true).
Definition gave := P.mkState (Some 0) (P.replace (P.threads read) 1 (P.Returned (inl 0))).
Definition signalled s := SourcePromiseSignalInstruction.reading s gave.

Lemma signal s : SourcePromiseSignalInstruction.wait s=P.initial 0 ->
 SourcePromiseSignalInstruction.Runs 1 0 (SourcePromiseSignalInstruction.state s SourcePromiseSignalInstruction.Begin) (SourcePromiseSignalInstruction.state (signalled s) SourcePromiseSignalInstruction.Done).
Proof.
 intro Wait.
 eapply SourcePromiseSignalInstruction.more with (mid:=SourcePromiseSignalInstruction.state (SourcePromiseSignalInstruction.reading s asked) SourcePromiseSignalInstruction.Waiting).
 - apply SourcePromiseSignalInstruction.invoke. rewrite Wait. reflexivity.
 - eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.tick with (actor:=1) (raw:=taken);reflexivity|].
   eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.tick with (actor:=1) (raw:=read);reflexivity|].
   eapply SourcePromiseSignalInstruction.more;[eapply SourcePromiseSignalInstruction.tick with (actor:=1) (raw:=gave);reflexivity|].
   eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.returned with (value:=0);reflexivity|].
   eapply SourcePromiseSignalInstruction.more;[apply SourcePromiseSignalInstruction.skip;discriminate|constructor].
Qed.

Definition releasing q:=SourceSchedulerQueueActorCallEntry.enter Body.Packet SourceSchedulerQueueActorCallEntry.CollectedRelease 1 q.
Definition released s:=SourcePromiseCallerAmbient.scheduled s (releasing (scheduler s)).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate 2).
Local Notation install := (SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate 2 1 0).
Local Notation packet := (SourceParallelSelectedResolve.packet d hash parts).

Lemma empty_tail q : SourceParallelSelectedClaim.buffer q=[] ->
 SourceSchedulerQueueActorState.actors Body.Packet (releasing q) 1=SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return None).
Proof.
 intro Empty. unfold releasing. rewrite SourceSchedulerQueueActorCallEntry.selected.
 change (SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.release (SourceParallelSelectedClaim.buffer q))=SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return None)).
 rewrite Empty. reflexivity.
Qed.

Lemma release s :
 SourceParallelSelectedPublish.returned (scheduler s) -> SourceParallelSelectedClaim.buffer (scheduler s)=[] ->
 SourceParallelSelectedPublish.activated (scheduler s) ->
 SourcePromiseCallerReleaseControlled.Executed ds hash base gate 2 1 0 s (released s) None.
Proof.
 intros [[answer At] Free] Empty Active. split;[|reflexivity].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.begin with (deps:=[]);[exact Active|exact Empty]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.collected;[exact Active|reflexivity]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.enter;[exact At|exact Free]|].
 eapply SourceSchedulerReleaseControl.more;[eapply SourceSchedulerReleaseControl.finish;exact (empty_tail _ Empty)|constructor].
Qed.

Definition Completed before result after :=
 install before after (packet result) None /\ history before after /\
 SourceParallelSelectedResolve.records after=[SourceParallelSelectedPublish.published (packet result)] /\
 SourceParallelSelectedResolve.array after=[SourceParallelSelectedResolve.ignored result] /\
 SourceParallelSelectedResolve.phase after=SourcePromiseFinePhase.Idle /\ PS.pending after 1=None /\
 SourcePromiseSignalInstruction.wait after=gave /\
 SourceSchedulerQueueActorState.actors Body.Packet (scheduler after) 1=SourceSchedulerQueueActorState.Ready (SourceDeferredCallerProgram.Return None).

Theorem finish before result published :
 SourceParallelSelectedPublish.Published mode fuel pins d hash parts base gate before result published ->
 Completed before result (released (signalled published)).
Proof.
 intros (ready & Reached & PublishRun & Earlier & Written & Idle & Pending & Array &
   Valid & Quiet & Returning & [Wait Empty] & Active).
 destruct Reached as (computed & resolved & Check & Phase1 & Resolve & Phase2 &
   Good & Path & Ready & _).
 pose proof (signal published Wait) as Signal.
 pose proof (release (signalled published) Returning Empty Active) as ReleaseRun.
 split.
 - exists computed,resolved,ready,result,
     (SourcePromiseSlotProgram.interpret bool (SourcePromiseFinePhase.goodB ds hash parts 0 result) [D.empty]).
   split;[reflexivity|split;[exact Check|split;[exact Phase1|split;[exact Resolve|]]]].
   split;[exact Good|]. exists published,(signalled published).
   exact (conj PublishRun (conj Signal ReleaseRun)).
 - split.
   + eapply SourcePromiseClaimAcquired.append;[exact Earlier|].
     eapply SourcePromiseClaimAcquired.append.
     * exact (SourcePromiseSignalInstruction.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ Signal).
     * exact (SourcePromiseCallerReleaseControlled.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ _ ReleaseRun).
   + split;[exact Written|split;[exact Array|split;[exact Idle|split;[exact Pending|]]]].
     split;[reflexivity|exact (empty_tail _ Empty)].
Qed.

Theorem installed_fault sharedId tStart k total times ms ns flush error :
 0<parts -> exists stopped result after visits,
 SourceParallelSelectedStopped.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 SourceParallelRuntimeControlledInstall.Body W.Value mode fuel pins ds hash parts base gate 2 1 0
   stopped after (packet result) None /\
 SourceParallelRuntimeMachine.Trace W.Value mode fuel pins ds hash parts base gate 2 stopped visits after /\
 Completed (caller stopped) result (caller after) /\
 CT.stopped W.Value after /\
 Q.stored D.Slot (SourceParallelSelectedResolve.ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (SourceParallelSelectedPublish.published_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (stopped & result & published & RaceRun & Stopped & PublishRun & Stored).
 pose proof (finish _ _ _ PublishRun) as Complete.
 destruct (C.lift W.Value mode fuel pins ds hash parts base gate 2 _ _
   (proj1 (proj2 Complete)) stopped eq_refl) as [visits Run].
 exists stopped,result,(C.scheduled W.Value stopped (released (signalled published))),visits.
 split;[exact RaceRun|split;[exact Stopped|split]].
 - exact (conj (proj1 Complete) eq_refl).
 - split;[apply SourceParallelRuntimeMachine.included;exact Run|].
   exact (conj Complete (conj Stopped Stored)).
Qed.
End Program.
End SourceParallelSelectedRelease.
Print Assumptions SourceParallelSelectedRelease.installed_fault.
