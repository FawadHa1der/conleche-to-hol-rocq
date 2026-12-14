(** Source-only physical Core helper for the exact sixteen refined rules.
    This contains no TaskFit or ordinary all-active protocol assumption.
    Held entry uses the actual returned local from HE.Ready. Queue steps,
    count observations and idle mutex primitives preserve only the four
    physical fields below. No compiler or kernel acceptance is claimed. *)
From ConLeche Require Import SourceParallelWorkerRefinedFoundation
 SourceParallelWorkerClaimMachine SourceParallelHeldEntryRuntime
 SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorHeldReadPhases SourceSchedulerQueueActorIdleRead
 SourceSchedulerQueueActorIdleMutex SourceSchedulerIdleMutexActions
 SourceSchedulerQueueActorAmbientExecution SourceSchedulerQueueActorPhysicalHistory
 SourceSchedulerQueueActorTailProgress SourceSchedulerRawDeferredState
 SourceSchedulerDeferredLock SourceSchedulerMutex SourceSchedulerMutexFinite
 SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceParallelRefinedQueueCore.
Module R:=SourceParallelWorkerRefinedFoundation.
Module W:=SourceParallelWorkerClaimMachine.
Module HE:=SourceParallelHeldEntryRuntime.
Module Q:=SourceSchedulerQueueActorState.
Module X:=SourceSchedulerQueueActorExecution.
Module L:=SourceSchedulerQueueActorHeldReadPhases.
Module IR:=SourceSchedulerQueueActorIdleRead.
Module IM:=SourceSchedulerQueueActorIdleMutex.
Module IA:=SourceSchedulerIdleMutexActions.
Module AM:=SourceSchedulerQueueActorAmbientExecution.
Module PH:=SourceSchedulerQueueActorPhysicalHistory.
Module TP:=SourceSchedulerQueueActorTailProgress.
Module Raw:=SourceSchedulerRawDeferredState.
Module K:=SourceSchedulerDeferredLock.
Module M:=SourceSchedulerMutex.
Module FM:=SourceSchedulerMutexFinite.
Module TO:=SourceDeferredTreeModifyOnly.
Module DP:=SourceDeferredCallerProgram.
Definition Packet:=R.Packet.

Definition Core hash base gate ds jobs(s:R.State):=
 Q.Valid Packet hash base gate ds jobs(R.queue s) /\
 Q.Quiet Packet(R.queue s) /\
 TO.Only(X.raw Packet(R.queue s)) /\ FM.Good(R.mutex s).

Theorem core_shared hash base gate ds jobs s:
 Core hash base gate ds jobs s->Raw.Valid Packet hash base gate ds jobs(Q.shared Packet(R.queue s)).
Proof. intro Before;exact(Q.shared_valid Packet hash base gate ds jobs(R.queue s)(proj1 Before)). Qed.

Theorem core_mutex_valid hash base gate ds jobs s:
 Core hash base gate ds jobs s->M.Valid(R.mutex s).
Proof.
 intro Before;pose proof(core_shared hash base gate ds jobs s Before)as Shared.
 exact(proj1(proj1(proj1(proj2 Shared)))).
Qed.

Lemma core_of_queue hash base gate ds jobs s q:
 R.queue s=q->Q.Valid Packet hash base gate ds jobs q->Q.Quiet Packet q->
 TO.Only(X.raw Packet q)->FM.Good(L.mutex Packet q)->Core hash base gate ds jobs s.
Proof.
 intros Queue Good Quiet Only Finite;unfold Core;rewrite Queue.
 split;[exact Good|split;[exact Quiet|split;[exact Only|]]].
 change(FM.Good(L.mutex Packet(R.queue s)));rewrite Queue;exact Finite.
Qed.

Lemma queue_frame hash base gate ds jobs before after:
 R.queue after=R.queue before->Core hash base gate ds jobs before->Core hash base gate ds jobs after.
Proof.
 intros Queue[Good[Quiet[Only Finite]]].
 eapply core_of_queue;[exact Queue|exact Good|exact Quiet|exact Only|exact Finite].
Qed.

(** Only physical queue execution is used here, not ambient Valid. *)
Theorem physical hash base gate ds jobs before after:
 X.Step Packet hash base gate ds jobs(R.queue before)(R.queue after)->
 Core hash base gate ds jobs before->Core hash base gate ds jobs after.
Proof.
 intros Actual[Good[Quiet[Only Finite]]].
 destruct(X.one Packet hash base gate ds jobs _ _ Actual Good Quiet)as[After[Ready RawRun]].
 assert(Single:X.Runs Packet hash base gate ds jobs(R.queue before)(R.queue after)).
 { eapply X.more;[exact Actual|constructor]. }
 eapply core_of_queue;[reflexivity|exact After|exact Ready| |].
 - exact(PH.only Packet hash base gate ds jobs _ _ Single Good Quiet Only).
 - exact(TP.finite_history Packet hash base gate ds jobs _ _ Single Good Quiet Finite).
Qed.

(** Allowed carries exactly the actual idle primitive's existing guard.
    Wait/release require inactive queue state; begin/acquire do not. *)
Theorem idle hash base gate ds jobs before after operation actor answer mutex:
 Core hash base gate ds jobs before->
 Q.actors Packet(R.queue before)actor=Q.Ready(DP.Return answer)->
 IA.Allowed operation(X.raw Packet(R.queue before))->
 IA.run operation actor(R.mutex before)=Some mutex->
 R.queue after=IM.apply_mutex Packet(R.queue before)mutex->
 Core hash base gate ds jobs after.
Proof.
 intros[Good[Quiet[Only Finite]]]Returned Allowed Actual Queue.
 destruct(IM.preserved Packet operation actor(R.queue before)mutex answer hash base gate ds jobs
  Good Quiet Returned Allowed Actual)as[After Ready].
 eapply core_of_queue;[exact Queue|exact After|exact Ready|exact Only|].
 change(FM.Good mutex);eapply FM.one;[eapply AM.mutex_step;exact Actual|exact Finite].
Qed.

Theorem entry hash base gate ds jobs before after actor answer:
 Core hash base gate ds jobs before->
 Q.actors Packet(R.queue before)actor=Q.Ready(DP.Return answer)->
 R.queue after=IR.enter Packet actor(R.queue before)->Core hash base gate ds jobs after.
Proof.
 intros[Good[Quiet[Only Finite]]]Returned Queue.
 eapply core_of_queue;[exact Queue| | |exact Only|exact Finite].
 - exact(IR.valid Packet actor(R.queue before)hash base gate ds jobs Good).
 - exact(IR.quiet Packet actor(R.queue before)answer Returned Quiet).
Qed.

Theorem preserved_step hash base gate ds jobs before actor after:
 R.Step before actor after->Core hash base gate ds jobs before->Core hash base gate ds jobs after.
Proof.
 intro Run;destruct Run as
 [s actor birth timing low high At
 |s actor birth timing low high previous requested At Returned Request
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor t raw event At Pending Fit Tick
 |s actor birth timing low high At TrueReply
 |s actor birth timing low high At Entry
 |s actor birth timing low high pc out At NotPending Read
 |s actor birth timing low high value At Pending Reply
 |s actor t raw event next At Pending Tick Observe
 |s actor birth timing low high sleeping At Returned FalseReply Count Inactive Wait
 |s actor birth timing low high value At Nonzero Returned FalseReply Count
 |s actor birth timing low high previous released At Returned Inactive Unlock
 |s actor birth timing low high previous acquired At Returned Acquire
 |s actor birth timing low high raw At Invoke
 |s actor birth timing low high answer At Reply];intro Before.
 - eapply queue_frame;[reflexivity|exact Before].
 - eapply idle with(operation:=IA.Request)(actor:=actor)(answer:=previous);
   [exact Before|exact Returned|exact I|exact Request|reflexivity].
 - eapply idle with(operation:=IA.Acquire)(actor:=actor)(answer:=previous);
   [exact Before|exact Returned|exact I|exact Acquire|reflexivity].
 - eapply queue_frame;[reflexivity|exact Before].
 - eapply queue_frame;[reflexivity|exact Before].
 - eapply queue_frame;[reflexivity|exact Before].
 - destruct(proj1(proj2 Entry))as[previous Returned].
   eapply entry with(actor:=actor)(answer:=previous);[exact Before|exact Returned|reflexivity].
 - eapply physical;[|exact Before].
   exact (L.actual Packet actor hash base gate ds jobs _ _ Read).
 - eapply physical;[|exact Before].
   exact (L.actual Packet actor hash base gate ds jobs _ _
     (L.resume Packet actor (R.queue s) value Pending Reply)).
 - eapply physical;[eapply X.count_tick;[exact Tick|exact Observe]|exact Before].
 - eapply idle with(operation:=IA.Wait)(actor:=actor)(answer:=Some 0);
   [exact Before|exact Returned|exact Inactive|exact Wait|reflexivity].
 - eapply queue_frame;[reflexivity|exact Before].
 - eapply idle with(operation:=IA.Release)(actor:=actor)(answer:=previous);
   [exact Before|exact Returned|exact Inactive|exact Unlock|reflexivity].
 - eapply idle with(operation:=IA.Acquire)(actor:=actor)(answer:=previous);
   [exact Before|exact Returned|exact I|exact Acquire|reflexivity].
 - eapply queue_frame;[reflexivity|exact Before].
 - eapply queue_frame;[reflexivity|exact Before].
Qed.

Theorem preserved hash base gate ds jobs before actors after:
 R.Runs before actors after->Core hash base gate ds jobs before->Core hash base gate ds jobs after.
Proof.
 intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply preserved_step;[exact H|exact Before]].
Qed.
End SourceParallelRefinedQueueCore.
Print Assumptions SourceParallelRefinedQueueCore.core_mutex_valid.
Print Assumptions SourceParallelRefinedQueueCore.preserved_step.
Print Assumptions SourceParallelRefinedQueueCore.preserved.
