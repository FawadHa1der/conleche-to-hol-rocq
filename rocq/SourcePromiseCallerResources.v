(** The shared commit-wait reference and mutex invariants follow from
    initialized actual caller execution. Caller availability and source lock
    ownership are control-flow obligations, not asserted here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseCallerScheduler SourcePromiseClaimedScheduler
 SourcePromiseFineSchedulerExecution SourceParallelInstallBody SourceTypedRefProtocol SourceTypedRefHistory
 SourceSchedulerMutex SourceSchedulerMutexFinite.
Unset Implicit Arguments.
Module SourcePromiseCallerResources.
Definition wait s:=SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)).
Definition mutex s:=SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body(SourcePromiseCallerScheduler.shared s)).
Definition Valid s:=(exists value,SourceTypedRefProtocol.Good value(wait s)) /\ SourceSchedulerMutex.Valid(mutex s) /\ SourceSchedulerMutexFinite.Good(mutex s).
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Lemma shared before after:SourcePromiseClaimedScheduler.Step mode fuel pins ds hash parts base gate jobs before after->
 ((exists value,SourceTypedRefProtocol.Good value(SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body before))) /\ SourceSchedulerMutex.Valid(SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body before)) /\ SourceSchedulerMutexFinite.Good(SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body before)))->
 ((exists value,SourceTypedRefProtocol.Good value(SourceParallelInstallBody.waiting(SourcePromiseFineSchedulerExecution.body after))) /\ SourceSchedulerMutex.Valid(SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body after)) /\ SourceSchedulerMutexFinite.Good(SourceParallelInstallBody.mutex(SourcePromiseFineSchedulerExecution.body after))).
Proof.
 intro Run;destruct Run;intros[Wait[Mutex Finite]];try exact(conj Wait(conj Mutex Finite)).
 - destruct Wait as[value Good];destruct(SourceTypedRefHistory.step_refinement nat unit value _ _ _ H Good)as[next[Observe After]].
   split;[exists next;exact After|split;assumption].
 - split;[exact Wait|split].
   + eapply SourceSchedulerMutex.one;[exact Mutex|exact H].
   + eapply SourceSchedulerMutexFinite.one;[exact H|exact Finite].
Qed.
Theorem step before after:SourcePromiseCallerScheduler.Step mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof.
 intros Run Before;destruct(SourcePromiseCallerScheduler.projected mode fuel pins ds hash parts base gate jobs before after Run)as[Equal|Actual].
 - unfold Valid,wait,mutex;rewrite Equal;exact Before.
 - eapply shared;[exact Actual|exact Before].
Qed.
Theorem history before after:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs before after->Valid before->Valid after.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply step;eassumption]. Qed.
Theorem initialized out:SourcePromiseCallerScheduler.Runs mode fuel pins ds hash parts base gate jobs(SourcePromiseCallerScheduler.initial ds hash base gate jobs)out->Valid out.
Proof.
 intro Run;eapply history;[exact Run|].
 split;[exists 0;apply SourceTypedRefProtocol.initial_good|split;[apply SourceSchedulerMutex.initialized|apply SourceSchedulerMutexFinite.initialized]].
Qed.
End Program.
End SourcePromiseCallerResources.
