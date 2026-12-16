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
Module Claim:=SourceParallelSelectedClaim.
Module Race:=SourceParallelSelectedStopped.
Module Resume:=SourceParallelSelectedResolve.
Module Publish:=SourceParallelSelectedPublish.
Module SigCall:=SourcePromiseSignalInstruction.
Module Release:=SourcePromiseCallerReleaseControlled.
Module ReleasePC:=SourceSchedulerReleaseControl.
Module Queue:=SourceSchedulerQueueActorState.
Module Entry:=SourceSchedulerQueueActorCallEntry.
Module DP:=SourceDeferredCallerProgram.
Module Ambient:=SourcePromiseCallerAmbient.
Module Phase:=SourcePromiseFinePhase.
Module Runtime:=SourceParallelRuntimeMachine.
Module Install:=SourceParallelRuntimeControlledInstall.
Module Installer:=SourcePromiseInstallerControlled.
Local Notation scheduler := Publish.scheduler.
Local Notation caller := (C.caller W.Value).

Definition asked := P.update (@P.initial nat unit 0) 1 P.WaitingGet.
Definition taken := P.mkState None (P.replace (P.threads asked) 1 (P.HeldGet 0 false)).
Definition read := P.update taken 1 (P.HeldGet 0 true).
Definition gave := P.mkState (Some 0) (P.replace (P.threads read) 1 (P.Returned (inl 0))).
Definition signalled s := SigCall.reading s gave.

Lemma signal s : SigCall.wait s=P.initial 0 ->
 SigCall.Runs 1 0 (SigCall.state s SigCall.Begin) (SigCall.state (signalled s) SigCall.Done).
Proof.
 intro Wait.
 eapply SigCall.more with (mid:=SigCall.state (SigCall.reading s asked) SigCall.Waiting).
 - apply SigCall.invoke. rewrite Wait. reflexivity.
 - eapply SigCall.more;[eapply SigCall.tick with (actor:=1) (raw:=taken);reflexivity|].
   eapply SigCall.more;[eapply SigCall.tick with (actor:=1) (raw:=read);reflexivity|].
   eapply SigCall.more;[eapply SigCall.tick with (actor:=1) (raw:=gave);reflexivity|].
   eapply SigCall.more;[apply SigCall.returned with (value:=0);reflexivity|].
   eapply SigCall.more;[apply SigCall.skip;discriminate|constructor].
Qed.

Definition releasing q:=Entry.enter Body.Packet Entry.CollectedRelease 1 q.
Definition released s:=Ambient.scheduled s (releasing (scheduler s)).

Section Program.
Variables (mode:CheckMode) (fuel:nat) (pins:list NatWfChecks.NatWfChecks.PinSet)
 (d:Declaration) (hash:Name->nat) (parts:nat)
 (base:SourceDeferredBase.SourceDeferredBase.BaseIdx) (gate:nat).
Local Notation ds := (d::[]).
Local Notation history := (PS.Runs mode fuel pins ds hash parts base gate 2).
Local Notation install := (Installer.Executed mode fuel pins ds hash parts base gate 2 1 0).
Local Notation packet := (Resume.packet d hash parts).

Lemma empty_tail q : Claim.buffer q=[] ->
 Queue.actors Body.Packet (releasing q) 1=Queue.Ready (DP.Return None).
Proof.
 intro Empty. unfold releasing. rewrite Entry.selected.
 change (Queue.Ready (DP.release (Claim.buffer q))=Queue.Ready (DP.Return None)).
 rewrite Empty. reflexivity.
Qed.

Lemma release s :
 Publish.returned (scheduler s) -> Claim.buffer (scheduler s)=[] ->
 Publish.activated (scheduler s) ->
 Release.Executed ds hash base gate 2 1 0 s (released s) None.
Proof.
 intros [[answer At] Free] Empty Active. split;[|reflexivity].
 eapply ReleasePC.more;[eapply ReleasePC.begin with (deps:=[]);[exact Active|exact Empty]|].
 eapply ReleasePC.more;[eapply ReleasePC.collected;[exact Active|reflexivity]|].
 eapply ReleasePC.more;[eapply ReleasePC.enter;[exact At|exact Free]|].
 eapply ReleasePC.more;[eapply ReleasePC.finish;exact (empty_tail _ Empty)|constructor].
Qed.

Definition Completed before result after :=
 install before after (packet result) None /\ history before after /\
 Resume.records after=[Publish.published (packet result)] /\
 Resume.array after=[Resume.ignored result] /\
 Resume.phase after=Phase.Idle /\ PS.pending after 1=None /\
 SigCall.wait after=gave /\
 Queue.actors Body.Packet (scheduler after) 1=Queue.Ready (DP.Return None).

Theorem finish before result published :
 Publish.Published mode fuel pins d hash parts base gate before result published ->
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
     (SourcePromiseSlotProgram.interpret bool (Phase.goodB ds hash parts 0 result) [D.empty]).
   split;[reflexivity|split;[exact Check|split;[exact Phase1|split;[exact Resolve|]]]].
   split;[exact Good|]. exists published,(signalled published).
   exact (conj PublishRun (conj Signal ReleaseRun)).
 - split.
   + eapply SourcePromiseClaimAcquired.append;[exact Earlier|].
     eapply SourcePromiseClaimAcquired.append.
     * exact (SigCall.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ Signal).
     * exact (Release.actual mode fuel pins ds hash parts base gate 2 1 0 _ _ _ ReleaseRun).
   + split;[exact Written|split;[exact Array|split;[exact Idle|split;[exact Pending|]]]].
     split;[reflexivity|exact (empty_tail _ Empty)].
Qed.

Theorem installed_fault sharedId tStart k total times ms ns flush error :
 0<parts -> exists stopped result after visits,
 Race.Interrupted mode fuel pins d hash parts base gate sharedId true tStart k total
   times ms ns flush error stopped /\
 CT.stopped W.Value stopped /\
 Install.Body W.Value mode fuel pins ds hash parts base gate 2 1 0
   stopped after (packet result) None /\
 Runtime.Trace W.Value mode fuel pins ds hash parts base gate 2 stopped visits after /\
 Completed (caller stopped) result (caller after) /\
 CT.stopped W.Value after /\
 Q.stored D.Slot (Resume.ignored result)=Some (Some D.empty).
Proof.
 intro Positive.
 destruct (Publish.published_fault mode fuel pins d hash parts base gate sharedId
   tStart k total times ms ns flush error Positive)
   as (stopped & result & published & RaceRun & Stopped & PublishRun & Stored).
 pose proof (finish _ _ _ PublishRun) as Complete.
 destruct (C.lift W.Value mode fuel pins ds hash parts base gate 2 _ _
   (proj1 (proj2 Complete)) stopped eq_refl) as [visits Run].
 exists stopped,result,(C.scheduled W.Value stopped (released (signalled published))),visits.
 split;[exact RaceRun|split;[exact Stopped|split]].
 - exact (conj (proj1 Complete) eq_refl).
 - split;[apply Runtime.included;exact Run|].
   exact (conj Complete (conj Stopped Stored)).
Qed.
End Program.
End SourceParallelSelectedRelease.
Print Assumptions SourceParallelSelectedRelease.installed_fault.
