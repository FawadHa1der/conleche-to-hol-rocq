(** A literal record call retains its selected worker phase, returns
    only the result kind requested, and consumes its own pending slot.
    Foreign worker/publication effects may still change other actors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseRecordCall SourcePromiseCallerScheduler SourcePromiseForeignScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineGlobalExecution SourcePromiseFineRecordAction SourceInstallCallerControl.
Unset Implicit Arguments.
Module SourcePromiseRecordCallerState.
Definition ResultKind command answer:=match command with
 |SourcePromiseRecordCall.Peek=>exists packet,answer=SourcePromiseRecordCall.Peeked packet|SourcePromiseRecordCall.Take=>exists value,answer=SourcePromiseRecordCall.Taken value end.
Definition Kind command s:=match SourcePromiseRecordCall.control s with
 |SourcePromiseRecordCall.Begin requested|SourcePromiseRecordCall.Waiting requested=>requested=command|SourcePromiseRecordCall.Done answer=>ResultKind command answer end.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs owner key:nat).
Theorem kind_one command before after:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Kind command before->Kind command after.
Proof.
 intro Run;destruct Run as[s requested Missing|s requested cell next event scheduler Free At Invoke Physical Records|
 s out requested Actual Before After Foreign|s cell value Pending At Reply|s cell answer Pending At Reply];intro Same;unfold Kind in Same|-*;cbn[SourcePromiseRecordCall.control]in Same|-*;subst command;try reflexivity.
 - destruct requested;unfold ResultKind;cbn[SourcePromiseRecordCall.absent];eexists;reflexivity.
 - unfold ResultKind;eexists;reflexivity.
 - unfold ResultKind;eexists;reflexivity.
Qed.
Theorem kind command before after answer:
 SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key(SourcePromiseRecordCall.state before(SourcePromiseRecordCall.Begin command))(SourcePromiseRecordCall.state after(SourcePromiseRecordCall.Done answer))->ResultKind command answer.
Proof.
 assert(Every:forall s out,SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key s out->Kind command s->Kind command out).
 { intros s out Run;induction Run;intro Before;[exact Before|apply IHRun;eapply kind_one;eassumption]. }
 intro Run;exact(Every _ _ Run eq_refl).
Qed.
Lemma foreign_phase before after:SourcePromiseForeignScheduler.Step mode fuel pins ds hash parts base gate jobs owner before after->SourcePromiseFineSchedulerExecution.workers after owner=SourcePromiseFineSchedulerExecution.workers before owner.
Proof.
 intro Run;destruct Run as[s actor out phase Different Worker|s index cell action next event scheduler Foreign At Allowed Invoke Physical Records|
 s scheduler Physical Records|s out event Physical|s out Physical];try reflexivity.
 - change(SourcePromiseFineGlobalExecution.replace(SourcePromiseFineSchedulerExecution.workers s)actor phase owner=SourcePromiseFineSchedulerExecution.workers s owner).
   unfold SourcePromiseFineGlobalExecution.replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity.
 - change(SourcePromiseFineRecordAction.after(SourcePromiseFineSchedulerExecution.workers s)action owner=SourcePromiseFineSchedulerExecution.workers s owner).
   destruct action;try reflexivity;unfold SourcePromiseForeignScheduler.Foreign in Foreign.
   unfold SourcePromiseFineRecordAction.after,SourcePromiseFineGlobalExecution.replace;apply Nat.eqb_neq in Foreign;rewrite Foreign;reflexivity.
Qed.
Theorem phase_one before after:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine after))owner=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine before))owner.
Proof.
 intro Run;destruct Run as[s command Missing|s command cell next event scheduler Free At Invoke Physical Records|
 s out command Actual Before After Foreign|s cell value Pending At Reply|s cell answer Pending At Reply];try reflexivity.
 - destruct command;reflexivity.
 - change(SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared out)owner=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared s)owner).
   destruct Foreign as[Same|Foreign];[rewrite Same;reflexivity|eapply foreign_phase;exact Foreign].
Qed.
Theorem phase before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine after))owner=SourcePromiseFineSchedulerExecution.workers(SourcePromiseCallerScheduler.shared(SourcePromiseRecordCall.machine before))owner.
Proof. intro Run;induction Run;[reflexivity|rewrite IHRun;eapply phase_one;exact H]. Qed.
Definition Free s:=match SourcePromiseRecordCall.control s with SourcePromiseRecordCall.Waiting _=>True|_=>SourcePromiseCallerScheduler.pending(SourcePromiseRecordCall.machine s)owner=None end.
Theorem free_one before after:SourcePromiseRecordCall.Step mode fuel pins ds hash parts base gate jobs owner key before after->Free before->Free after.
Proof. intro Run;destruct Run;intro Before;try exact I;try exact Before;apply SourceInstallCallerControl.same. Qed.
Theorem free_history before after:SourcePromiseRecordCall.Runs mode fuel pins ds hash parts base gate jobs owner key before after->Free before->Free after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply free_one;eassumption]. Qed.
End Program.
End SourcePromiseRecordCallerState.
