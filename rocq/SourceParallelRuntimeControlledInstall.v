(** The literal controlled installer lifts to the common runtime. Its
    body contains only actual installer control and exact unchanged runtime
    components. A generic trace and returned-value certificate are derived
    properties, never instruction premises. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourceParallelCallerMachine SourceParallelCallerTrace SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseInstallerResources SourcePromiseInstallerRetainedResources SourcePromiseLookupAvailable SourcePromiseFinePhase SourcePromiseClaimAcquired SourcePromiseInstallerControlled
 SourcePromiseFineHistory SourceTypedRefProtocol SourceInstallPublicationControl SourceInstallRecordState
 SourceSchedulerQueueActorState SourcePromiseCallerPhysical SourceDeferredCallerProgram.
From ConLeche Require Import SourceParallelRuntimeMachine SourcePromiseInstallerControlledHistory.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledInstall.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Body before after packet continuation:=
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key
  (SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after)packet continuation /\
 after=SourceParallelCallerMachine.scheduled T before(SourceParallelCallerMachine.caller T after).
Theorem actual origin before after packet continuation:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)(SourceParallelCallerMachine.caller T origin) ->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
  (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true))) ->
 Body before after packet continuation -> exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros Prefix Claim[Executed Frame].
 pose proof(SourcePromiseInstallerControlledHistory.actual mode fuel pins ds hash parts base gate jobs owner key
  (SourceParallelCallerMachine.caller T origin)(SourceParallelCallerMachine.caller T before)(SourceParallelCallerMachine.caller T after)packet continuation Prefix Claim Executed)as Run.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Run before eq_refl)as[visits Actual].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Actual).
Qed.
Theorem complete stride programs prefix origin acquired:
 0<parts->SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T acquired)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T acquired))owner=SourcePromiseFinePhase.Idle->SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T acquired))))->SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T acquired)->
 exists visits after packet continuation cell,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs acquired visits after /\
 SourcePromiseInstallerControlled.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T acquired)(SourceParallelCallerMachine.caller T after) packet continuation /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseInstallerRetainedResources.Ready owner continuation(SourceParallelCallerMachine.caller T after) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))))key /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return continuation) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T acquired /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T acquired /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T acquired /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T acquired.
Proof.
 intros Parts Prefix Take Idle Earlier Resources.
 pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseInstallerControlled.complete mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T origin)(SourceParallelCallerMachine.caller T acquired)Parts Initialized Take Idle Earlier Resources)
 as(out & packet & continuation & cell & Executed & Body & Final & Free & Ready & Meaning & At & Value & Return).
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body acquired eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T acquired out),packet,continuation,cell;split;[exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)|].
 split;[exact Executed|split;[exact Free|split;[exact Ready|split;[exact Meaning|split;[exact At|split;[exact Value|split;[exact Return|]]]]]]].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelRuntimeControlledInstall.
Print Assumptions SourceParallelRuntimeControlledInstall.complete.

Print Assumptions SourceParallelRuntimeControlledInstall.actual.
