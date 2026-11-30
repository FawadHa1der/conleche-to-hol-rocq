(** An actor outside a queue call can execute source idle mutex/condition
    operations alongside active queue callers. All private queue controls,
    actual references and pending acquisition obligations are preserved.
    The enclosing worker control must select these operations in source order. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerIdleMutexActions SourceSchedulerQueueActorState
 SourceSchedulerQueueActorRebase SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution
 SourceSchedulerRawDeferredInterleave SourceSchedulerDeferredCallerState SourceDeferredCallerProgram
 SourceSchedulerDeferredActions SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceSchedulerMutex SourceSchedulerQueueActorMutexProtocol.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorIdleMutex.
Section Payload.
Context(V:Type).
Definition apply_mutex s mutex:=SourceSchedulerQueueActorState.mkState V(SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)mutex)(SourceSchedulerQueueActorState.actors V s).
Theorem caller who s mutex:SourceSchedulerQueueActorState.caller V who(apply_mutex s mutex)=SourceSchedulerQueueActorState.rebase V(SourceSchedulerQueueActorState.caller V who s)(SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)mutex).
Proof. unfold SourceSchedulerQueueActorState.caller,SourceSchedulerQueueActorState.rebase;rewrite SourceSchedulerQueueActorState.local_at;reflexivity. Qed.
Theorem actual operation who s mutex hash base gate ds jobs:
 SourceSchedulerIdleMutexActions.Allowed operation(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))->
 SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))))=Some mutex->
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V(apply_mutex s mutex)).
Proof. intros Allowed Run;apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceSchedulerIdleMutexActions.raw;[exact Allowed|exact Run]|reflexivity]. Qed.
Theorem preserved operation who s mutex answer hash base gate ds jobs:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer)->
 SourceSchedulerIdleMutexActions.Allowed operation(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))->
 SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))))=Some mutex->
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs(apply_mutex s mutex) /\ SourceSchedulerQueueActorState.Quiet V(apply_mutex s mutex).
Proof.
 intros Valid Quiet At Allowed Run.
 pose proof(actual operation who s mutex hash base gate ds jobs Allowed Run)as Actual.
 pose proof(SourceSchedulerRawDeferredExecution.one V hash base gate ds jobs _ _(SourceSchedulerQueueActorState.shared_valid V hash base gate ds jobs s Valid)Actual)as Shared.
 assert(Phases:forall observer,SourceSchedulerQueueActorRebase.Phases V observer(SourceSchedulerDeferredCallerState.shared V(SourceSchedulerQueueActorState.caller V observer s))(SourceSchedulerDeferredActions.sync V(SourceSchedulerQueueActorState.shared V s)mutex)).
 { intro observer;rewrite SourceSchedulerQueueActorState.shared_caller;split;reflexivity. }
 split;intro observer.
 - destruct(Nat.eq_dec observer who)as[Equal|Different].
   + subst observer;unfold SourceSchedulerQueueActorState.caller;cbn[apply_mutex SourceSchedulerQueueActorState.actors SourceSchedulerQueueActorState.shared];rewrite At;exact Shared.
   + rewrite caller;eapply SourceSchedulerQueueActorRebase.valid;[exact Shared|exact(Phases observer)| |apply Valid].
     rewrite SourceSchedulerQueueActorState.shared_caller;intro Acquiring;eapply SourceSchedulerIdleMutexActions.acquiring;[exact Different|exact Run|exact Acquiring].
 - rewrite caller;eapply SourceSchedulerQueueActorRebase.quiet;[exact(Phases observer)|apply Quiet].
Qed.
Theorem other_protocol operation who s mutex observer:observer<>who->
 SourceSchedulerIdleMutexActions.run operation who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerQueueActorState.shared V s))))=Some mutex->
 SourceSchedulerQueueActorMutexProtocol.Valid V observer(SourceSchedulerQueueActorState.caller V observer s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V observer(SourceSchedulerQueueActorState.caller V observer(apply_mutex s mutex)).
Proof.
 intros Different Run Before;rewrite caller;apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact Before].
 pose proof(SourceSchedulerQueueActorMutexProtocol.not_sleeping V observer(SourceSchedulerQueueActorState.caller V observer s)Before)as Awake.
 rewrite SourceSchedulerQueueActorState.shared_caller in Awake|-*.
 exact(SourceSchedulerIdleMutexActions.other_awake operation who _ mutex observer Different Run Awake).
Qed.
End Payload.
End SourceSchedulerQueueActorIdleMutex.
Print Assumptions SourceSchedulerQueueActorIdleMutex.actual.
Print Assumptions SourceSchedulerQueueActorIdleMutex.preserved.
Print Assumptions SourceSchedulerQueueActorIdleMutex.other_protocol.
