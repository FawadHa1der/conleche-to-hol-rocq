(** Actual extended-runtime prefixes establish the full claim invariant.
    A true returned tryTake consequently has both ownership and the
    original unresolved promise, even after locked scheduler reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelCallerMachine
 SourceParallelReadClaims SourceParallelReadRecordHistory SourcePromiseClaimReadyInvariant
 SourcePromiseAvailableTakeFresh SourcePromiseAvailableFreshClaim SourcePromiseCallerScheduler
 SourcePromiseRecordCall SourcePromiseClaimedPhase SourcePromiseFineSchedulerExecution.
Unset Implicit Arguments.
Module SourceParallelReadClaimReady.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module V:=SourcePromiseClaimReadyInvariant.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem initialized stride programs visits after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits after->V.Valid ds(M.caller T after).
Proof.
 intro Run;destruct(SourceParallelReadClaims.initialized T mode fuel pins ds hash parts base gate jobs stride programs visits after Run)as[Holds Records].
 split;[exact Holds|split;[exact Records|exact(SourceParallelReadRecordHistory.initialized T mode fuel pins ds hash parts base gate jobs stride programs visits after Run)]].
Qed.
Theorem acquired stride programs visits before after owner key:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state(M.caller T before)(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state(M.caller T after)(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared(M.caller T after)))owner key /\
 SourcePromiseAvailableFreshClaim.Fresh key(SourcePromiseCallerScheduler.shared(M.caller T after)).
Proof.
 intros Prefix Call;eapply SourcePromiseAvailableTakeFresh.actual;[eapply initialized;exact Prefix|exact Call].
Qed.
End Program.
End SourceParallelReadClaimReady.
Print Assumptions SourceParallelReadClaimReady.acquired.
