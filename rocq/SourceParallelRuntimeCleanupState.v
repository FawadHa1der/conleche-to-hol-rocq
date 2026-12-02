(** The cleanup phase keeps the actual common runtime state. Only its
    promise array changes; record claims and pending calls are retained.
    Cleanup is deliberately separate from the pre-cleanup claim invariant:
    an empty error-resolution is not an installed checker packet. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelCallerMachine SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourceParallelRuntimeCleanupState.
Section Result.
Context(T:Type).
Definition slots(s:SourceParallelCallerMachine.State T):=
 SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body
 (SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))).
Definition changed(s:SourceParallelCallerMachine.State T)values:=
 let caller:=SourceParallelCallerMachine.caller T s in
 let shared:=SourcePromiseCallerScheduler.shared caller in
 let body:=SourcePromiseFineSchedulerExecution.body shared in
 SourceParallelCallerMachine.state T
 (SourcePromiseCallerScheduler.state
  (SourcePromiseFineSchedulerExecution.state
   (SourceParallelInstallBody.mkState values(SourceParallelInstallBody.scheduler body)
    (SourceParallelInstallBody.waiting body)(SourceParallelInstallBody.mutex body))
   (SourcePromiseFineSchedulerExecution.workers shared))
  (SourcePromiseCallerScheduler.pending caller))
 (SourceParallelCallerMachine.live T s)(SourceParallelCallerMachine.stop T s)
 (SourceParallelCallerMachine.self T s)(SourceParallelCallerMachine.counters T s).
Theorem readback s values:slots(changed s values)=values.
Proof. reflexivity. Qed.
Theorem overwrite s first last:changed(changed s first)last=changed s last.
Proof. reflexivity. Qed.
Theorem same s:changed s(slots s)=s.
Proof. destruct s as[[[body workers]pending]live stop self counters];destruct body;reflexivity. Qed.
Theorem frame s values:
 SourceParallelCallerMachine.live T(changed s values)=SourceParallelCallerMachine.live T s /\
 SourceParallelCallerMachine.stop T(changed s values)=SourceParallelCallerMachine.stop T s /\
 SourceParallelCallerMachine.self T(changed s values)=SourceParallelCallerMachine.self T s /\
 SourceParallelCallerMachine.counters T(changed s values)=SourceParallelCallerMachine.counters T s /\
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T(changed s values))=
 SourcePromiseCallerScheduler.pending(SourceParallelCallerMachine.caller T s) /\
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T(changed s values)))=
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s)) /\
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T(changed s values))))=
 SourceParallelInstallBody.scheduler(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))) /\
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T(changed s values))))=
 SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))) /\
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T(changed s values))))=
 SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s))).
Proof. repeat split;reflexivity. Qed.
End Result.
End SourceParallelRuntimeCleanupState.
Print Assumptions SourceParallelRuntimeCleanupState.frame.
