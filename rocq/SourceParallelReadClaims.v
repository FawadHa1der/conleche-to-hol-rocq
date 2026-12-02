(** The locked read extension preserves the existing publication and
    promise-claim foundation. It neither invents a publication nor changes
    a promise while reading the scheduler's deferred count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelRuntimeMachine SourceParallelCallerMachine
 SourcePromiseCallerLockedRead SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceInstallPublicationControl.
Unset Implicit Arguments.
Module SourceParallelReadClaims.
Section Result.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition shared s:=SourcePromiseCallerScheduler.shared(SourceParallelCallerMachine.caller T s).
Definition Valid s:=SourcePromiseClaimedScheduler.Holds(shared s) /\
 Forall(SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet)(SourcePromiseFineSchedulerExecution.records(shared s)).
Theorem read_holds owner before after value:
 SourcePromiseCallerLockedRead.Call ds hash base gate jobs owner before after value->
 SourcePromiseClaimedScheduler.Holds(SourcePromiseCallerScheduler.shared before)->
 SourcePromiseClaimedScheduler.Holds(SourcePromiseCallerScheduler.shared after).
Proof.
 intro Run;pose proof(SourcePromiseCallerLockedRead.records ds hash base gate jobs owner before after value Run)as Records.
 unfold SourcePromiseClaimedScheduler.Holds;rewrite Records.
 destruct Run as[physical[Call After]];subst after;intro Before;exact Before.
Qed.
Theorem one before after:
 SourceParallelRuntimeReadMachine.Step T mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read];intro Before.
 - destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ Actual)as[Same|Caller].
   + unfold Valid,shared;rewrite Same;exact Before.
   + destruct(SourcePromiseCallerScheduler.projected mode fuel pins ds hash parts base gate jobs _ _ Caller)as[Same|Shared].
     * unfold Valid,shared;rewrite Same;exact Before.
     * destruct Before as[Holds Records];split.
       -- exact(SourcePromiseClaimedScheduler.preserved mode fuel pins ds hash parts base gate jobs _ _ Shared Holds).
       -- exact(SourcePromiseClaimedScheduler.valid_step mode fuel pins ds hash parts base gate jobs _ _ Shared Records).
 - destruct Read as[caller[Call After]];subst after;destruct Before as[Holds Records];split.
   + eapply read_holds;[exact Call|exact Holds].
   + change(Forall(SourceInstallPublicationControl.Valid SourceParallelInstallBody.Packet)
      (SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared caller))).
     rewrite(SourcePromiseCallerLockedRead.records ds hash base gate jobs owner _ _ value Call);exact Records.
Qed.
Theorem history before visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs before visits after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized stride programs visits after:
 SourceParallelRuntimeReadMachine.Trace T mode fuel pins ds hash parts base gate jobs
 (SourceParallelCallerMachine.initial T ds hash base gate jobs stride programs)visits after->Valid after.
Proof.
 intro Run;eapply history;[exact Run|split].
 - exact(SourcePromiseClaimedScheduler.initialized ds hash base gate jobs).
 - exact(SourcePromiseClaimedScheduler.initial_records ds hash base gate jobs).
Qed.
End Result.
End SourceParallelReadClaims.
Print Assumptions SourceParallelReadClaims.initialized.
