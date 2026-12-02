(** Resume the actual installer after the literal acquisition selected the
    self-install branch. The prior peek and successful claim are recovered
    from source control, and only the body is executed from the acquired
    endpoint; no second claim is issued. Timing and deferRecord still wrap
    this marking-free body in the enclosing source driver. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseAcquirePrelude SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourceParallelCallerMachine SourceParallelCallerTrace SourceParallelCallerReceipt SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseInstallerResources SourcePromiseLookupAvailable SourcePromiseFinePhase SourcePromiseClaimAcquired SourcePromiseInstallerComputed
 SourcePromiseFineHistory SourceTypedRefProtocol SourceInstallPublicationControl SourceInstallRecordState
 SourceSchedulerQueueActorState SourcePromiseCallerPhysical SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceParallelAcquiredInstall.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs prefix origin acquired:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix origin->
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T origin)(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T acquired)(SourcePromiseAcquirePrelude.Done SourcePromiseAcquirePrelude.SelfInstall))->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T acquired))owner=SourcePromiseFinePhase.Idle->SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T acquired))))->SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T acquired)->
 exists visits after packet continuation cell,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs acquired visits after /\
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourcePromiseInstallerComputed.Executed mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T acquired)(SourceParallelCallerMachine.caller T after) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))))key /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))owner=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return continuation) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T acquired /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T acquired /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T acquired /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T acquired.
Proof.
 intros Parts Prefix Acquire Idle Earlier Resources.
 pose proof(SourceParallelCallerMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseAcquirePrelude.selected mode fuel pins ds hash parts base gate jobs owner key _ _ _ Acquire)as[observed[Read Take]].
 assert(Observed:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)observed).
 { eapply SourcePromiseClaimAcquired.append;[exact Initialized|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Read)]. }
 destruct(SourcePromiseInstallerComputed.complete mode fuel pins ds hash parts base gate jobs owner key observed(SourceParallelCallerMachine.caller T acquired)Parts Observed Take Idle Earlier Resources)
 as(out & packet & continuation & cell & Executed & Body & Final & Free & Ready & Meaning & At & Value & Return).
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body acquired eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T acquired out),packet,continuation,cell;split;[exact Run|split].
 - eapply SourceParallelCallerReceipt.installed with(claimed:=acquired)(endpoint:=SourceParallelCallerMachine.scheduled T acquired out)(owner:=owner)(cell:=cell).
   + eapply SourceParallelCallerTrace.first;exact Run.
   + eapply SourceParallelCallerTrace.last;exact Run.
   + exact Executed.
   + exact At.
   + exact Value.
 - split;[exact Executed|split;[exact Free|split;[exact Ready|split;[exact Meaning|split;[exact At|split;[exact Value|split;[exact Return|]]]]]]].
   split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelAcquiredInstall.
