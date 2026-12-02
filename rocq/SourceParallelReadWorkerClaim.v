(** The worker's tryTake call executes after arbitrary extended-runtime prefixes,
    including actual locked count reads, in the same runtime and selects
    its literal true/false control branch using the actual returned boolean.
    A failed claim clears the continuation; neither branch changes timing.
    Installer resources and the selected worker phase are carried by the
    actual call, including the source missing-record branch. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceDeferredBase SourceParallelCallerMachine SourceParallelRuntimeMachine SourceParallelRuntimeReadMachine SourcePromiseRecordReadyInvariant
 SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseAvailableRecordProgress SourcePromiseRecordCallerState
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourceParallelInstallBody SourcePromisePublishFootprint
 SourcePromiseInstallerResources SourceSchedulerWorkerControl SourceSchedulerWorkerTrace SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadWorkerClaim.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs prefix before(timing:SourceStats.WStats)(cont:option nat)(low high:nat):
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner=SourcePromiseFinePhase.Idle->
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T before)->exists visits after answer,
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T after)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken answer))) /\
 SourceSchedulerWorkerTrace.Runs SourceStats.WStats(length ds)
 (SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high(SourceSchedulerWorkerControl.Take key))
 [SourceSchedulerWorkerControl.Taken SourceStats.WStats answer]
 (if answer then SourceSchedulerWorkerControl.mkState SourceStats.WStats timing cont low high(SourceSchedulerWorkerControl.Install key)
 else SourceSchedulerWorkerControl.mkState SourceStats.WStats timing None low high SourceSchedulerWorkerControl.Choose) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))=SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Prefix Free Idle Resources.
 pose proof(SourceParallelRuntimeReadMachine.initialized T mode fuel pins ds hash parts base gate jobs stride programs prefix before Prefix)as Initialized.
 change(SourcePromiseRecordReadyInvariant.Valid ds hash base gate jobs(SourceParallelCallerMachine.caller T before))in Initialized.
 destruct(SourcePromiseAvailableRecordProgress.complete mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)SourcePromiseRecordCall.Take Initialized Free)
 as(out & reply & Call & Final & OutFree & Frame).
 destruct(SourcePromiseRecordCallerState.kind mode fuel pins ds hash parts base gate jobs owner key SourcePromiseRecordCall.Take _ _ _ Call)as[answer Equal];subst reply.
 pose proof(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)as Actual.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Actual before eq_refl)as[visits Run].
 assert(OutIdle:SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared out)owner=SourcePromiseFinePhase.Idle).
 { pose proof(SourcePromiseRecordCallerState.phase mode fuel pins ds hash parts base gate jobs owner key _ _ Call)as Phase.
   cbn[SourcePromiseRecordCall.machine]in Phase;rewrite Phase;exact Idle. }
 assert(OutReady:SourcePromiseInstallerResources.Ready owner out)by(eapply SourcePromiseInstallerResources.publication;[exact Frame|exact Resources]).
 exists visits,(SourceParallelCallerMachine.scheduled T before out),answer;split;[apply(SourceParallelRuntimeReadMachine.included T mode fuel pins ds hash parts base gate jobs);exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)|split;[exact Call|split]].
 - destruct answer;eapply SourceSchedulerWorkerTrace.more;[reflexivity|constructor|reflexivity|constructor].
 - split;[exact OutFree|split;[exact OutIdle|split;[exact OutReady|split;[exact(proj1(proj2 Frame))|]]]].
   split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelReadWorkerClaim.
Print Assumptions SourceParallelReadWorkerClaim.complete.
