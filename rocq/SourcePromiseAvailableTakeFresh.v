(** The literal successful tryTake call returns with the original
    unresolved promise. Both ownership and freshness are derived from
    maintained actual-runtime invariants, including the call's actual interleaving. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseFineSchedulerExecution
 SourcePromiseFineRecordAction SourcePromiseAvailableFreshClaim SourcePromiseClaimAcquired SourcePromiseClaimedPhase
 SourceParallelInstallBody SourceInstallPublicationControl SourceInstallTakeWaiting SourceInstallPublicationArray
 SourceSchedulerQueueActorPacketOrigin SourceTypedRefProtocol SourcePromiseClaimReadyInvariant.
Unset Implicit Arguments.
Module SourcePromiseAvailableTakeFresh.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Definition Holds s:=match SourcePromiseRecordCall.control s with
 |SourcePromiseRecordCall.Waiting SourcePromiseRecordCall.Take=>SourcePromiseAvailableFreshClaim.ReplyFresh owner key(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine s))
 |SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)=>SourcePromiseAvailableFreshClaim.Fresh key(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine s))
 |_=>True end.
Theorem one before after:
 SourcePromiseClaimReadyInvariant.Valid ds(SourcePromiseRecordCall.machine before)->
 SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Holds before->Holds after.
Proof.
 intros Prefix Run;destruct Run as[s command Missing|s command cell next event scheduler Free Selected Call Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Returned|s cell answer Pending At Returned];intro Prior.
 - destruct command;exact I.
 - destruct command;[exact I|].
   intros observed At Reply.
   change(nth_error(SourceSchedulerQueueActorPacketOrigin.records SourceParallelInstallBody.Packet scheduler)key=Some observed)in At.
   rewrite Records in At;rewrite(SourceInstallPublicationArray.same SourceParallelInstallBody.Packet(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))key cell next Selected)in At.
   injection At as Equal;subst observed.
   change(option_map(fun out=>(out,SourceTypedRefProtocol.Silent))
    (SourceInstallPublicationControl.take SourceParallelInstallBody.Packet owner cell)=Some(next,event))in Call.
   destruct(SourceInstallPublicationControl.take SourceParallelInstallBody.Packet owner cell)as[mid|]eqn:Take;[|discriminate].
   injection Call as Equal Event;subst next.
   rewrite(SourceInstallTakeWaiting.invoked SourceParallelInstallBody.Packet owner cell mid Take)in Reply;discriminate.
 - destruct command;[exact I|].
   destruct Foreign as[Same|Foreign].
   + unfold Holds in *;cbn[SourcePromiseRecordCall.control SourcePromiseRecordCall.machine]in *;rewrite Same;exact Prior.
   + eapply SourcePromiseAvailableFreshClaim.preserved;[exact Prefix|exact Foreign|exact Prior].
 - exact I.
 - destruct answer;[exact(Prior cell At Returned)|exact I].
Qed.
Theorem history before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->
 SourcePromiseClaimReadyInvariant.Valid ds(SourcePromiseRecordCall.machine before)->
 Holds before->Holds after.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Prefix Prior.
 - exact Prior.
 - apply IH.
   + destruct(SourcePromiseRecordCall.projected mode fuel pins ds hash parts base gate jobs owner key s mid First)as[Same|Actual].
     * rewrite Same;exact Prefix.
     * eapply SourcePromiseClaimReadyInvariant.one;[exact Actual|exact Prefix].
   + eapply one;[exact Prefix|exact First|exact Prior].
Qed.
Theorem actual before after:
 SourcePromiseClaimReadyInvariant.Valid ds before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared after))owner key /\
 SourcePromiseAvailableFreshClaim.Fresh key(SourcePromiseCallerScheduler.shared after).
Proof.
 intros Prefix Call;split.
 - eapply SourcePromiseClaimReadyInvariant.acquired;[exact(proj2(proj2 Prefix))|exact Call].
 - exact(history _ _ Call Prefix I).
Qed.
End Program.
End SourcePromiseAvailableTakeFresh.
