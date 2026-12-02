(** A successful actual claim identifies a real declaration index.
    Its bound follows from the maintained publication-array history. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseClaimReadyInvariant SourcePromiseRecordHistoryInvariant
 SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseClaimedPhase SourceInstallPublicationArray SourceParallelInstallBody.
Unset Implicit Arguments.
Module SourcePromiseAvailableTakeBound.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)
 (gate jobs owner key:nat).
Theorem actual before after:
 SourcePromiseClaimReadyInvariant.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
 (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))
 (SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 key<length ds.
Proof.
 intros Prefix Call.
 pose proof(proj2(proj2 Prefix))as HistoryBefore.
 destruct(SourcePromiseClaimReadyInvariant.acquired mode fuel pins ds hash parts base gate jobs owner key before after HistoryBefore Call)as[cell[At Held]].
 change(nth_error(SourcePromiseFineSchedulerExecution.records
  (SourcePromiseCallerScheduler.shared after))key=Some cell)in At.
 destruct(SourcePromiseRecordHistoryInvariant.history mode fuel pins ds hash parts base gate jobs before after
 (SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)HistoryBefore)as[events History].
 pose proof(SourceInstallPublicationArray.length_preserved SourceParallelInstallBody.Packet _ _ _ History)as Size.
 unfold SourceInstallPublicationArray.initial in Size;rewrite repeat_length in Size.
 assert(Inside:key<length(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))).
 { apply nth_error_Some;rewrite At;discriminate. }
 rewrite Size in Inside;exact Inside.
Qed.
End Program.
End SourcePromiseAvailableTakeBound.
Print Assumptions SourcePromiseAvailableTakeBound.actual.
