(** One caller's queue protocol persists across arbitrary simultaneous
    queue execution without imposing this grammar on any other actor.
    In particular a completed call returns the selected caller to an
    idle/released mutex phase even when unrelated workers are asleep. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexCommands
 SourceSchedulerQueueActorMutexOther SourceSchedulerQueueActorRouting SourceSchedulerQueueActorTickFrames
 SourceDeferredConcurrentRefs SourceDeferredMutexProjection SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceDeferredCallerLockGrammar.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorCallerProtocol.
Section Payload.
Context(V:Type)(observer:nat).
Definition Valid s:=SourceSchedulerQueueActorMutexProtocol.Valid V observer(SourceSchedulerQueueActorState.caller V observer s).
Theorem command who hash base gate ds jobs s out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who s)out->Valid s->Valid(SourceSchedulerQueueActorState.select V who s out).
Proof.
 intros Run Before;unfold Valid;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst who;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorMutexCommands.one;[exact Run|exact Before].
 - rewrite(SourceSchedulerQueueActorState.other V who s out observer Different);apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact Before].
   rewrite SourceSchedulerQueueActorState.shared_caller;rewrite<-(SourceSchedulerQueueActorState.shared_caller V who s).
   eapply SourceSchedulerQueueActorMutexOther.phase;[exact Different|exact Run|].
   pose proof(SourceSchedulerQueueActorMutexProtocol.not_sleeping V observer(SourceSchedulerQueueActorState.caller V observer s)Before)as Awake.
   rewrite SourceSchedulerQueueActorState.shared_caller in Awake|-*;exact Awake.
Qed.
Theorem count_refresh s ref event next:SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before;unfold Valid;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact Before];rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.count_observed _ ref event next Observe);reflexivity.
Qed.
Theorem tree_refresh s ref event next:SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before;unfold Valid;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact Before];rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.tree_observed _ ref event next Observe);reflexivity.
Qed.
Theorem routing hash base gate ds jobs s out:SourceSchedulerQueueActorRouting.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run;intro Before;unfold Valid;rewrite SourceSchedulerQueueActorRouting.replaced_caller;
 apply SourceSchedulerQueueActorMutexProtocol.rebase;[rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact Before|rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact Before].
Qed.
Theorem one hash base gate ds jobs s out:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s who out Actual|s caller ref event next Tick Observe|s caller ref event next Tick Observe|s out Actual];intro Before.
 - eapply command;[exact Actual|exact Before].
 - eapply count_refresh;[exact Observe|exact Before].
 - eapply tree_refresh;[exact Observe|exact Before].
 - eapply routing;[exact Actual|exact Before].
Qed.
Theorem history hash base gate ds jobs s out:SourceSchedulerQueueActorExecution.Runs V hash base gate ds jobs s out->Valid s->Valid out.
Proof. intro Run;induction Run;intro Before;[exact Before|apply IHRun;eapply one;[exact H|exact Before]]. Qed.
Theorem returned s answer:Valid s->SourceSchedulerQueueActorState.actors V s observer=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerQueueActorState.shared V s)).
Proof.
 intros Before At;unfold Valid,SourceSchedulerQueueActorState.caller in Before;rewrite At in Before.
 destruct Before as[mode[Typed Phase]];pose proof(SourceDeferredCallerLockGrammar.return_free mode answer Typed)as Free;subst mode;exact Phase.
Qed.
End Payload.
End SourceSchedulerQueueActorCallerProtocol.
Print Assumptions SourceSchedulerQueueActorCallerProtocol.history.
Print Assumptions SourceSchedulerQueueActorCallerProtocol.returned.
