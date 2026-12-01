(** Literal checking executes in the same caller state as tryTake.
    Foreign calls retain the suspended caller's pending state; each own
    query uses the actual deferred reply and keeps the promise array. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseCallerForeign SourcePromiseCheckingInstruction
 SourcePromiseClaimedScheduler SourcePromiseClaimedPhase SourcePromiseClaimedInterleave SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFinePhase SourceParallelInstallBody SourcePromiseRecordCall
 SourcePromiseClaimAcquired SourcePromiseTakeFreshReturned SourcePromiseForeignFreshClaim.
Unset Implicit Arguments.
Module SourcePromiseCallerChecking.
Definition local s owner phase:=SourcePromiseCallerScheduler.state
 (SourcePromiseFineSchedulerExecution.working(SourcePromiseCallerScheduler.shared s)owner(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))phase)(SourcePromiseCallerScheduler.pending s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Inductive Runs:SourcePromiseCallerScheduler.State->SourcePromiseCallerScheduler.State->Prop:=
 |done:forall s,Runs s s
 |foreign:forall s mid out,SourcePromiseCallerForeign.Step mode fuel pins ds hash parts base gate jobs owner s mid->Runs mid out->Runs s out
 |query:forall s phase out,
   SourcePromiseCheckingInstruction.Step mode fuel pins ds hash parts key(SourceParallelInstallBody.promises(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)))(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner)phase->
   Runs(local s owner phase)out->Runs s out.
Theorem projected before after:Runs before after->SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared before)->SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared before))owner key->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after /\
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared before)(SourcePromiseCallerScheduler.shared after).
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH|s phase out Query Rest IH];intros Good Held.
 - split;constructor.
 - pose proof(SourcePromiseCallerForeign.shared mode fuel pins ds hash parts base gate jobs owner s mid First)as Shared.
   assert(Middle:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared mid)/\SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared mid))owner key).
   { destruct Shared as[Same|Actual].
     - rewrite Same;split;assumption.
     - destruct(SourcePromiseForeignScheduler.retained mode fuel pins ds hash parts base gate jobs owner key _ _ Actual Good Held)as[Valid[Owned Same]];split;assumption. }
   destruct(IH(proj1 Middle)(proj2 Middle))as[Caller Interleave];split.
   + eapply SourcePromiseCallerScheduler.more;[eapply SourcePromiseCallerForeign.actual;exact First|exact Caller].
   + destruct Shared as[Same|Actual].
     * rewrite<-Same;exact Interleave.
     * eapply SourcePromiseClaimedInterleave.foreign;[exact Actual|exact Interleave].
 - pose proof(SourcePromiseCheckingInstruction.claimed mode fuel pins ds hash parts key(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared s))owner _ _ _ Held Query)as Claimed.
   destruct(IH Good Held)as[Caller Interleave];split.
   + eapply SourcePromiseCallerScheduler.more;[apply SourcePromiseCallerScheduler.unchanged;[apply SourcePromiseClaimedScheduler.worker;exact Claimed|reflexivity]|exact Caller].
   + eapply SourcePromiseClaimedInterleave.local;[exact Claimed|exact Interleave].
Qed.
Theorem pending before after:Runs before after->SourcePromiseCallerScheduler.pending after owner=SourcePromiseCallerScheduler.pending before owner.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH|s phase out Query Rest IH];[reflexivity| |exact IH].
 rewrite IH;eapply SourcePromiseCallerForeign.pending;exact First.
Qed.
Theorem executed before claimed computed:
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)before->
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key
  (SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin SourcePromiseRecordCall.Take))(SourcePromiseRecordCall.state claimed(SourcePromiseRecordCall.Done(SourcePromiseRecordCall.Taken true)))->
 Runs claimed computed->
 SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)computed /\
 SourcePromiseClaimedInterleave.Runs mode fuel pins ds hash parts base gate jobs owner(SourcePromiseCallerScheduler.shared claimed)(SourcePromiseCallerScheduler.shared computed) /\
 SourcePromiseClaimedPhase.Owns(SourcePromiseFineSchedulerExecution.records(SourcePromiseCallerScheduler.shared computed))owner key /\ SourcePromiseForeignFreshClaim.Fresh key(SourcePromiseCallerScheduler.shared computed).
Proof.
 intros Prefix Call Query.
 destruct(SourcePromiseTakeFreshReturned.actual mode fuel pins ds hash parts base gate jobs owner key before claimed Prefix Call)as[Held Fresh].
 assert(Initialized:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)claimed).
 { eapply SourcePromiseClaimAcquired.append;[exact Prefix|exact(SourcePromiseRecordCall.actual mode fuel pins ds hash parts base gate jobs owner key _ _ Call)]. }
 destruct(SourcePromiseCallerScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Initialized)as[visits History].
 assert(Good:SourcePromiseForeignScheduler.Valid(SourcePromiseCallerScheduler.shared claimed)).
 { eapply SourcePromiseClaimedScheduler.valid_history;[exact History|apply SourcePromiseClaimedScheduler.initial_records]. }
 destruct(projected claimed computed Query Good Held)as[Caller Interleave].
 destruct(SourcePromiseClaimedInterleave.history mode fuel pins ds hash parts base gate jobs owner key _ _ Interleave Good Held)as[Valid[Owned Same]].
 split;[eapply SourcePromiseClaimAcquired.append;[exact Initialized|exact Caller]|split;[exact Interleave|split;[exact Owned|]]].
 unfold SourcePromiseForeignFreshClaim.Fresh;rewrite Same;exact Fresh.
Qed.
End Program.
End SourcePromiseCallerChecking.
