(** The actual locked-count read leaves the publication records intact.
    Every initialized extended-runtime prefix consequently retains the
    concrete record history needed to justify a returned claim. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelRuntimeMachine
 SourceParallelCallerMachine SourcePromiseCallerLockedRead SourcePromiseRecordHistoryInvariant
 SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelReadRecordHistory.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module V:=SourcePromiseRecordHistoryInvariant.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Valid s:=V.Valid ds(M.caller T s).
Theorem one before after:R.Step T mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read];intro Before.
 - destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs before after Actual)as[Same|Caller].
   + unfold Valid;rewrite Same;exact Before.
   + eapply V.one;[exact Caller|exact Before].
 - destruct Read as[caller[Call After]];subst after.
   unfold Valid,V.Valid in *;cbn[M.caller M.scheduled].
   rewrite(SourcePromiseCallerLockedRead.records ds hash base gate jobs owner _ _ value Call);exact Before.
Qed.
Theorem history before visits after:R.Trace T mode fuel pins ds hash parts base gate jobs before visits after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized stride programs visits after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits after->Valid after.
Proof. intro Run;eapply history;[exact Run|apply(V.initialized mode fuel pins ds hash parts base gate jobs)]. Qed.
End Program.
End SourceParallelReadRecordHistory.
Print Assumptions SourceParallelReadRecordHistory.initialized.
