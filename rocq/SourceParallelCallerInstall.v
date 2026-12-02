(** The constructed claimed installer runs inside the common caller/live
    machine. Shared scheduler effects are derived by projection, while the
    same live, stop, statistics and counter objects remain attached throughout.
    This is the body bridge; task PCs and marking/native effects remain open. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelCallerMachine SourceParallelCallerProjection SourceParallelCallerTrace SourceParallelCallerReceipt
 SourcePromiseCallerScheduler SourcePromiseRecordCall SourcePromiseInstallerComputed SourcePromiseClaimAcquired
 SourcePromiseInstallerResources SourcePromiseLookupAvailable SourcePromiseFineSchedulerExecution SourcePromiseFinePhase
 SourceParallelInstallBody SourcePromiseFineHistory SourceInstallPublicationControl SourceInstallRecordState SourceTypedRefProtocol
 SourceSchedulerQueueActorState SourcePromiseCallerPhysical SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelCallerInstall.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem complete stride programs prefix before claimed:
 0<parts->SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(SourceParallelCallerMachine.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared claimed)owner=SourcePromiseFinePhase.Idle->SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared claimed)))->
 SourcePromiseInstallerResources.Ready owner claimed->exists visits after packet continuation cell,
 SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet /\
 SourcePromiseInstallerComputed.Executed mode fuel pins ds hash parts base gate jobs owner key claimed(SourceParallelCallerMachine.caller T after) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 packet=SourcePromiseFineHistory.expected mode fuel pins ds hash parts(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))))key /\
 nth_error(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))key=Some cell /\
 SourceTypedRefProtocol.cell(SourceInstallPublicationControl.reference SourceParallelInstallBody.Packet cell)=Some(SourceInstallRecordState.Done SourceParallelInstallBody.Packet packet) /\
 SourceSchedulerQueueActorState.actors SourceParallelInstallBody.Packet(SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after))owner=
 SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return continuation) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Parts Prefix Claim Idle Earlier Resources.
 pose proof(SourceParallelCallerMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseInstallerComputed.complete mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)claimed Parts Initialized Claim Idle Earlier Resources)
 as(out & packet & continuation & cell & Executed & Run & Final & Free & Ready & Meaning & At & Value & Return).
 pose proof(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Claim)as ClaimActual.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ ClaimActual before eq_refl)as[claimVisits ClaimTrace].
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Run(SourceParallelCallerMachine.scheduled T before claimed)eq_refl)as[bodyVisits BodyTrace].
 change(SourceParallelCallerMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.scheduled T before claimed)bodyVisits(SourceParallelCallerMachine.scheduled T before out))in BodyTrace.
 destruct(SourceParallelCallerTrace.append T mode fuel pins ds hash parts base gate jobs _ _ _ _ _ ClaimTrace BodyTrace)as[visits[Actual Members]].
 exists visits,(SourceParallelCallerMachine.scheduled T before out),packet,continuation,cell;split;[exact Actual|split].
 - eapply SourceParallelCallerReceipt.installed with(claimed:=SourceParallelCallerMachine.scheduled T before claimed)(endpoint:=SourceParallelCallerMachine.scheduled T before out)(owner:=owner)(cell:=cell).
   + apply Members;right;eapply SourceParallelCallerTrace.first;exact BodyTrace.
   + apply Members;right;eapply SourceParallelCallerTrace.last;exact BodyTrace.
   + exact Executed.
   + exact At.
   + exact Value.
 - split;[exact Executed|].
 split;[exact Free|].
 split;[exact Ready|].
 split;[exact Meaning|].
 split;[exact At|].
 split;[exact Value|].
 split;[exact Return|].
 split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelCallerInstall.
