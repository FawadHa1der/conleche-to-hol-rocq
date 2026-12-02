(** The source peek/conditional-claim prefix now starts from the dynamic
    runtime, including earlier live calls and private-reference effects.
    Its read receipt and held claim refer to actual runtime endpoints; the
    chosen prefix preserves all other runtime objects and entry resources. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseAcquirePrelude SourcePromiseAcquireEntry SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourceParallelCallerMachine SourceParallelCallerTrace SourceParallelCallerReceipt SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseInstallerResources SourcePromiseLookupAvailable SourcePromiseFinePhase SourcePromiseClaimedPhase.
From ConLeche Require Import SourceParallelRuntimeMachine.
Unset Implicit Arguments.
Module SourceParallelRuntimeAcquire.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Selected visits after result:=match result with
 |SourcePromiseAcquirePrelude.Available packet=>SourceParallelCallerReceipt.Returned T mode fuel pins ds hash parts base gate jobs visits key packet
 |SourcePromiseAcquirePrelude.SelfInstall=>SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))owner key
 |SourcePromiseAcquirePrelude.WaitDone=>True end.
Theorem complete stride programs prefix before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))))->SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T before)->exists visits after result,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T before)(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))(SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T after)(SourcePromiseAcquirePrelude.Done result)) /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))) /\ SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\ Selected visits after result /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Prefix Free Idle Earlier Resources.
 pose proof(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix)as Initialized.
 destruct(SourcePromiseAcquireEntry.complete mode fuel pins ds hash parts base gate jobs owner key(SourceParallelCallerMachine.caller T before)Initialized Free Idle Earlier Resources)
 as(out & result & Control & After & Available & Phase & Slots & Ready & Frame & History).
 pose proof(SourcePromiseAcquirePrelude.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Control)as Actual.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Actual before eq_refl)as[visits Run].
 exists visits,(SourceParallelCallerMachine.scheduled T before out),result;split;[exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run)|split;[exact Control|split;[exact Available|split;[exact Phase|split;[exact Slots|split;[exact Ready|split]]]]]].
 - destruct result;unfold Selected.
   + eapply SourceParallelCallerReceipt.read with(before:=before)(endpoint:=SourceParallelCallerMachine.scheduled T before out)(owner:=owner).
     * eapply SourceParallelCallerTrace.first;exact Run.
     * eapply SourceParallelCallerTrace.last;exact Run.
     * exact History.
   + eapply SourcePromiseAcquireEntry.held;[exact Initialized|exact History].
   + exact I.
 - split;[reflexivity|split;[reflexivity|split;reflexivity]].
Qed.
End Program.
End SourceParallelRuntimeAcquire.
