(** Initialized shared execution simultaneously preserves worker
    provenance, the actual scheduler resources, commit-wait cell and
    finite mutex state. These facts are derived across interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseSchedulerExecution SourcePromiseSchedulerProjection
 SourcePromiseSchedulerRecord SourcePromiseGlobalInvariant SourceParallelInstallBody SourceParallelWorkerInitial
 SourceSchedulerQueueActorAmbientExecution SourceTypedRefProtocol SourceTypedRefHistory
 SourceSchedulerMutex SourceSchedulerMutexFinite.
Unset Implicit Arguments.
Module SourcePromiseSchedulerInvariant.
Module S:=SourcePromiseSchedulerExecution.
Module B:=SourceParallelInstallBody.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Definition Aux s:=(exists value,SourceTypedRefProtocol.Good value(B.waiting(S.body s))) /\
 SourceSchedulerMutex.Valid(B.mutex(S.body s)) /\ SourceSchedulerMutexFinite.Good(B.mutex(S.body s)).
Definition Valid s:=SourcePromiseGlobalInvariant.Valid mode fuel pins ds hash parts(length ds)(S.project s) /\
 SourceSchedulerQueueActorAmbientExecution.Valid B.Packet hash base gate ds jobs(B.scheduler(S.body s)) /\ Aux s.
Theorem initial:Valid(S.initial ds hash base gate jobs).
Proof.
 split.
 - rewrite SourcePromiseSchedulerProjection.initial;apply SourcePromiseGlobalInvariant.initial.
 - split;[exact(proj1(SourceParallelWorkerInitial.resources ds hash base gate jobs 0))|].
   split;[exists 0;apply SourceTypedRefProtocol.initial_good|split;[apply SourceSchedulerMutex.initialized|apply SourceSchedulerMutexFinite.initialized]].
Qed.
Theorem auxiliary s out:S.Step mode fuel pins ds hash parts base gate jobs s out->Aux s->Aux out.
Proof.
 intro Run;destruct Run as[s owner out phase Actual|s key cell action next event scheduler At Allowed Call Actual Records|
 s scheduler Actual Records|s out event Actual|s out Actual];intro Before;try exact Before.
 - destruct Before as[[value Good][Mutex Finite]].
   destruct(SourceTypedRefHistory.step_refinement nat unit value(B.waiting(S.body s))event out Actual Good)as[next[Observed After]].
   split;[exists next;exact After|split;assumption].
 - destruct Before as[Wait[Mutex Finite]];split;[exact Wait|split].
   + eapply SourceSchedulerMutex.one;[exact Mutex|exact Actual].
   + eapply SourceSchedulerMutexFinite.one;[exact Actual|exact Finite].
Qed.
Theorem one s out:S.Step mode fuel pins ds hash parts base gate jobs s out->Valid s->Valid out.
Proof.
 intros Run[Global[Shared AuxBefore]];split.
 - destruct(SourcePromiseSchedulerProjection.one mode fuel pins ds hash parts base gate jobs s out Run)as[Same|Actual].
   + rewrite Same;exact Global.
   + eapply SourcePromiseGlobalInvariant.step;[exact Actual|exact Global].
 - split.
   + eapply SourcePromiseSchedulerRecord.valid;[exact Run|exact Shared].
   + eapply auxiliary;[exact Run|exact AuxBefore].
Qed.
Theorem history s visits out:S.Trace mode fuel pins ds hash parts base gate jobs s visits out->Valid s->Valid out.
Proof.
 intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]].
Qed.
Theorem reachable visits out:S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits out->Valid out.
Proof. intro Run;eapply history;[exact Run|apply initial]. Qed.
End Program.
End SourcePromiseSchedulerInvariant.
