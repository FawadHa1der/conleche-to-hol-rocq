(** Mutex grammar applies only while an actor is executing a queue call.
    A returned queue control can represent another worker phase, including
    holding or waiting on the condition mutex. Actual queue commands cannot
    execute from a returned control, and all other active callers retain
    their phase across concrete idle-worker operations. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution
 SourceSchedulerQueueActorCommands SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredTailCaller
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram SourceSchedulerQueueActorMutexProtocol
 SourceSchedulerQueueActorMutexCommands SourceSchedulerQueueActorMutexOther SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorRouting SourceSchedulerQueueActorTickFrames SourceDeferredConcurrentRefs
 SourceDeferredMutexProjection SourceSchedulerMutex SourceSchedulerDeferredLock SourceSchedulerRawDeferredState
 SourceSchedulerIdleMutexActions SourceSchedulerQueueActorIdleMutex SourceSchedulerQueueActorCallEntry
 SourceDeferredCallerLockGrammar.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorActiveProtocol.
Definition Active local:Prop:=match local with SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return _)=>False|_=>True end.
Section Payload.
Context(V:Type).
Definition Valid s:=forall who,Active(SourceSchedulerQueueActorState.actors V s who)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s).
Theorem enabled who hash base gate ds jobs s out:SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->Active(SourceSchedulerQueueActorState.local V s).
Proof.
 intro Run;destruct Run;cbn[SourceSchedulerQueueActorState.local Active];try exact I.
 - destruct H;cbn[SourceSchedulerQueueActorState.local Active];try exact I.
   + destruct op;exact I.
   + match goal with Actual:SourceSchedulerDeferredTailCaller.Step _ _ _ _ _ _ _|-_=>destruct Actual;exact I end.
 - destruct H;exact I.
Qed.
Theorem command who hash base gate ds jobs s out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who s)out->Valid s->Valid(SourceSchedulerQueueActorState.select V who s out).
Proof.
 intros Run Before observer ActiveOut;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;rewrite SourceSchedulerQueueActorState.selected;apply SourceSchedulerQueueActorMutexCommands.one with(hash:=hash)(base:=base)(gate:=gate)(ds:=ds)(jobs:=jobs)(s:=SourceSchedulerQueueActorState.caller V who s);[exact Run|apply Before].
   pose proof(enabled who hash base gate ds jobs _ out Run)as Enabled;unfold SourceSchedulerQueueActorState.caller in Enabled;rewrite SourceSchedulerQueueActorState.local_at in Enabled;exact Enabled.
 - rewrite(SourceSchedulerQueueActorPaths.other V who s out observer Different)in ActiveOut;pose proof(Before observer ActiveOut)as Protocol.
   rewrite(SourceSchedulerQueueActorState.other V who s out observer Different);apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact Protocol].
   rewrite SourceSchedulerQueueActorState.shared_caller;rewrite<-(SourceSchedulerQueueActorState.shared_caller V who s).
   apply SourceSchedulerQueueActorMutexOther.phase with(who:=who)(hash:=hash)(base:=base)(gate:=gate)(ds:=ds)(jobs:=jobs);[exact Different|exact Run|].
   pose proof(SourceSchedulerQueueActorMutexProtocol.not_sleeping V observer(SourceSchedulerQueueActorState.caller V observer s)Protocol)as Awake;rewrite SourceSchedulerQueueActorState.shared_caller in Awake|-*;exact Awake.
Qed.
Theorem count_refresh s ref event next:SourceDeferredConcurrentRefs.observe_count(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before observer ActiveOut;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact(Before observer ActiveOut)].
 rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.count_observed _ ref event next Observe);reflexivity.
Qed.
Theorem tree_refresh s ref event next:SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerQueueActorExecution.raw V s)ref event=Some next->Valid s->Valid(SourceSchedulerQueueActorExecution.refresh V s next).
Proof.
 intros Observe Before observer ActiveOut;rewrite SourceSchedulerQueueActorExecution.refreshed_caller.
 unfold SourceSchedulerQueueActorTickFrames.target;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact(Before observer ActiveOut)].
 rewrite SourceSchedulerQueueActorState.shared_caller.
 change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerQueueActorExecution.raw V s)))observer).
 rewrite(SourceDeferredMutexProjection.tree_observed _ ref event next Observe);reflexivity.
Qed.
Theorem routing hash base gate ds jobs s out:SourceSchedulerQueueActorRouting.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run;intros Before observer ActiveOut;rewrite SourceSchedulerQueueActorRouting.replaced_caller;
 apply SourceSchedulerQueueActorMutexProtocol.rebase;[rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact(Before observer ActiveOut)|rewrite SourceSchedulerQueueActorState.shared_caller;reflexivity|exact(Before observer ActiveOut)].
Qed.
Theorem one hash base gate ds jobs s out:SourceSchedulerQueueActorExecution.Step V hash base gate ds jobs s out->Valid s->Valid out.
Proof.
 intro Run;destruct Run as[s who out Actual|s caller ref event next Tick Observe|s caller ref event next Tick Observe|s out Actual];intro Before.
 - eapply command;[exact Actual|exact Before].
 - eapply count_refresh;[exact Observe|exact Before].
 - eapply tree_refresh;[exact Observe|exact Before].
 - eapply routing;[exact Actual|exact Before].
Qed.
Theorem idle operation who s mutex answer:SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))))=Some mutex->
 Valid s->Valid(SourceSchedulerQueueActorIdleMutex.apply_mutex V s mutex).
Proof.
 intros At Run Before observer ActiveOut;assert(Different:observer<>who).
 { intro Equal;subst observer;change(Active(SourceSchedulerQueueActorState.actors V s who))in ActiveOut;rewrite At in ActiveOut;exact ActiveOut. }
 apply SourceSchedulerQueueActorIdleMutex.other_protocol with(operation:=operation)(who:=who);[exact Different|exact Run|apply Before;exact ActiveOut].
Qed.
Theorem entry call who s:
 SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerQueueActorState.shared V s))->Valid s->Valid(SourceSchedulerQueueActorCallEntry.enter V call who s).
Proof.
 intros Phase Before observer ActiveOut;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;rewrite SourceSchedulerQueueActorCallEntry.selected_caller;exists SourceDeferredCallerLockGrammar.Free;split;[apply SourceSchedulerQueueActorCallEntry.typed|exact Phase].
 - rewrite SourceSchedulerQueueActorCallEntry.other by exact Different;apply Before.
   unfold SourceSchedulerQueueActorCallEntry.enter in ActiveOut;cbn[SourceSchedulerQueueActorState.actors]in ActiveOut;apply Nat.eqb_neq in Different;rewrite Different in ActiveOut;exact ActiveOut.
Qed.
End Payload.
End SourceSchedulerQueueActorActiveProtocol.
Print Assumptions SourceSchedulerQueueActorActiveProtocol.one.
Print Assumptions SourceSchedulerQueueActorActiveProtocol.idle.
Print Assumptions SourceSchedulerQueueActorActiveProtocol.entry.
