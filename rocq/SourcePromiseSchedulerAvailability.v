(** Resolver availability is derived from initialized worker execution,
    rather than assumed for every promise at a later cleanup call. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromisePhaseAvailability SourcePromiseFineSchedulerExecution
 SourcePromiseFineGlobalExecution SourcePromiseFineRecordAction SourcePromiseFinePhase SourceParallelInstallBody
 SourceParallelWorkerInitial SourcePromiseProtocol SourcePromiseResolverProgress SourceDeferredPromiseLookup.
Unset Implicit Arguments.
Module SourcePromiseSchedulerAvailability.
Module S:=SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Module W:=SourcePromiseFinePhase.
Module R:=SourcePromiseFineRecordAction.
Module A:=SourcePromisePhaseAvailability.
Definition Holds s:=forall owner,A.Safe owner(SourceParallelInstallBody.promises(S.body s))(S.workers s owner).
Lemma initial ds hash base gate jobs:Holds(S.initial ds hash base gate jobs).
Proof.
 intros owner key cell At Quiet.
 change(nth_error(repeat(SourcePromiseProtocol.initial SourceDeferredPromiseLookup.Slot)(length ds))key=Some cell)in At.
 apply nth_error_In in At;apply repeat_spec in At;subst cell;left;reflexivity.
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem one before after:S.Step mode fuel pins ds hash parts base gate jobs before after->Holds before->Holds after.
Proof.
 intro Run;destruct Run as[s actor out phase Actual|s key cell action next event scheduler At Allowed Call Actual Records|
 s scheduler Actual Records|s out event Actual|s out Actual];intro Before;try exact Before.
 - intro owner;unfold A.Safe in *;cbn[S.working S.body SourceParallelInstallBody.promises S.workers].
   unfold G.replace;destruct(owner=?actor)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst owner;exact(A.own mode fuel pins ds hash parts actor _ _ _ _ Actual(Before actor)).
   + apply Nat.eqb_neq in Equal;exact(A.foreign mode fuel pins ds hash parts owner actor _ _ _ _ _ Equal Actual(Before owner)).
 - destruct action as[actor|actor|actor packet|actor];try exact Before.
   intro owner;change(A.Safe owner(SourceParallelInstallBody.promises(S.body s))(G.replace(S.workers s)actor W.Idle owner)).
   unfold G.replace;destruct(owner=?actor)eqn:Equal.
   + apply Nat.eqb_eq in Equal;subst owner;change(S.workers s actor=W.Ready key packet)in Allowed.
     specialize(Before actor);rewrite Allowed in Before;exact Before.
   + exact(Before owner).
Qed.
Theorem history before visits after:S.Trace mode fuel pins ds hash parts base gate jobs before visits after->Holds before->Holds after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;eassumption]. Qed.
Theorem initialized visits after:S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits after->Holds after.
Proof. intro Run;eapply history;[exact Run|apply initial]. Qed.
End Program.
End SourcePromiseSchedulerAvailability.
Print Assumptions SourcePromiseSchedulerAvailability.initialized.
