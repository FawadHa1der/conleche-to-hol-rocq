(** Foreign callers preserve the suspended actor's fine installer
    phase. The literal commit-wait handshake preserves every worker phase.
    These are instruction-derived facts used for source task re-entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceDeferredBase SourcePromiseForeignScheduler
 SourcePromiseCallerForeign SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineGlobalExecution SourcePromiseFinePhase SourcePromiseFineRecordAction SourcePromiseSignalInstruction.
Unset Implicit Arguments.
Module SourcePromiseCallerPhaseFrame.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs observer:nat).
Theorem shared before after:SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs observer before after->SourcePromiseFineSchedulerExecution.workers after observer=SourcePromiseFineSchedulerExecution.workers before observer.
Proof.
 intro Run;destruct Run as[s actor out phase Different Worker|s key cell action next event scheduler ForeignCall At Allowed Call Physical Records|s scheduler Actual Records|s out event Actual|s out Actual].
 - change((if observer=?actor then phase else SourcePromiseFineSchedulerExecution.workers s observer)=SourcePromiseFineSchedulerExecution.workers s observer).
   destruct(Nat.eqb_spec observer actor);[contradiction|reflexivity].
 - destruct action;cbn[SourcePromiseFineSchedulerExecution.recorded SourcePromiseFineSchedulerExecution.workers SourcePromiseFineRecordAction.after];try reflexivity.
   change((if observer=?owner then SourcePromiseFinePhase.Idle else SourcePromiseFineSchedulerExecution.workers s observer)=SourcePromiseFineSchedulerExecution.workers s observer).
   change(observer<>owner)in ForeignCall;destruct(Nat.eqb_spec observer owner);[contradiction|reflexivity].
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Theorem caller before after:SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs observer before after->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared after)observer=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared before)observer.
Proof.
 intro Run;destruct(SourcePromiseCallerForeign.shared mode fuel pins ds hash parts base gate jobs observer before after Run)as[Same|Actual];[rewrite Same;reflexivity|apply shared;exact Actual].
Qed.
End Program.
Theorem signal owner key before after:SourcePromiseSignalInstruction.Runs owner key before after->
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine after))=
 SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseSignalInstruction.machine before)).
Proof.
 intro Run;induction Run;[reflexivity|rewrite IHRun;destruct H;reflexivity].
Qed.
End SourcePromiseCallerPhaseFrame.
Print Assumptions SourcePromiseCallerPhaseFrame.caller.
