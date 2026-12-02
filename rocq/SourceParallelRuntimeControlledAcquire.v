(** The dynamic runtime acquisition carries the resolved prefix needed
    by its selected branch. A successful peek advances it by one using
    actual publication provenance; self-install and wait keep the previous
    prefix until their own literal branch completes. All original runtime
    traces, replies, entry resources and untouched references are retained. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseAcquirePrelude SourcePromiseAcquireEntry SourcePromiseCallerScheduler SourcePromiseRecordCall
 SourceParallelCallerMachine SourceParallelCallerTrace SourceParallelCallerReceipt SourcePromiseFineSchedulerExecution SourceParallelInstallBody
 SourcePromiseInstallerResources SourcePromiseLookupAvailable SourcePromiseFinePhase SourcePromiseClaimedPhase.
From ConLeche Require Import SourceParallelRuntimeMachine SourceParallelRuntimeAcquire SourcePromiseCallerAvailable.
Unset Implicit Arguments.
Module SourceParallelRuntimeControlledAcquire.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Call before after result:=
 SourcePromiseAcquirePrelude.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T before)(SourcePromiseAcquirePrelude.Reading(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Peek)))
  (SourcePromiseAcquirePrelude.state(SourceParallelCallerMachine.caller T after)(SourcePromiseAcquirePrelude.Done result)) /\
 after=SourceParallelCallerMachine.scheduled T before(SourceParallelCallerMachine.caller T after).
Theorem actual before after result:Call before after result->exists visits,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after.
Proof.
 intros[Control Frame].
 pose proof(SourcePromiseAcquirePrelude.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Control)as Body.
 destruct(SourceParallelCallerMachine.lift T mode fuel pins ds hash parts base gate jobs _ _ Body before eq_refl)as[visits Run].
 exists visits;rewrite Frame;exact(SourceParallelRuntimeMachine.included T mode fuel pins ds hash parts base gate jobs _ _ _ Run).
Qed.
Definition Advanced after result:=SourcePromiseLookupAvailable.Before
 (match result with SourcePromiseAcquirePrelude.Available _=>S key|_=>key end)
 (SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))).
Theorem complete stride programs prefix before:
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs(SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)prefix before->
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T before)owner=None->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))owner=SourcePromiseFinePhase.Idle->
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T before))))->SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T before)->exists visits after result,
 SourceParallelRuntimeMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after /\
 Call before after result /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T after)owner=None /\ SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after))owner=SourcePromiseFinePhase.Idle /\
 SourcePromiseLookupAvailable.Before key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T after)))) /\ Advanced after result /\ SourcePromiseInstallerResources.Ready owner(SourceParallelCallerMachine.caller T after) /\
 SourceParallelCallerMachine.live T after=SourceParallelCallerMachine.live T before /\ SourceParallelCallerMachine.stop T after=SourceParallelCallerMachine.stop T before /\ SourceParallelCallerMachine.self T after=SourceParallelCallerMachine.self T before /\ SourceParallelCallerMachine.counters T after=SourceParallelCallerMachine.counters T before.
Proof.
 intros Prefix Free Idle Earlier Resources.
 destruct(SourceParallelRuntimeAcquire.complete T mode fuel pins ds hash parts base gate jobs owner key stride programs prefix before Prefix Free Idle Earlier Resources)
 as(visits & after & result & Run & Control & Available & Phase & Slots & Ready & Choice & Live & Stop & Self & Counters).
 assert(Next:Advanced after result).
 { destruct result as[packet| |];cbn[Advanced].
   - eapply SourcePromiseCallerAvailable.acquired.
     + exact(SourceParallelRuntimeMachine.callers T mode fuel pins ds hash parts base gate jobs _ _ _ Prefix).
     + exact Control.
     + exact Earlier.
   - exact Slots.
   - exact Slots. }
 assert(Attached:after=SourceParallelCallerMachine.scheduled T before(SourceParallelCallerMachine.caller T after)).
 { unfold SourceParallelCallerMachine.scheduled;rewrite <-Live,<-Stop,<-Self,<-Counters;destruct after;reflexivity. }
 exists visits,after,result;split;[exact Run|split;[split;[exact Control|exact Attached]|]].
 repeat first[assumption|split].
Qed.
End Program.
End SourceParallelRuntimeControlledAcquire.
Print Assumptions SourceParallelRuntimeControlledAcquire.complete.

Print Assumptions SourceParallelRuntimeControlledAcquire.actual.
