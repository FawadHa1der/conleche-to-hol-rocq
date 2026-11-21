(** Selected queue commands cannot disturb another caller's pending lock
    acquisition. Unlock changes only its owner; notification cannot wake
    a caller whose actual mutex phase is Acquiring. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorCommands SourceSchedulerQueueActorRebase
 SourceSchedulerMutexCallerFrames SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredCriticalStages
 SourceDeferredConcurrentRefs SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish SourceSchedulerRawDeferredEntry
 SourceDeferredTransactionRouting SourceSchedulerRoutedQueue SourceSchedulerDeferredTailCaller SourceSchedulerDeferredCallerState
 SourceSchedulerDeferredLockCaller SourceSchedulerRoutedState.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexFrames.
Lemma finished who s out:SourceSchedulerDeferredLock.finish who s=Some out->forall observer,observer<>who->
 SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex out)observer=SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex s)observer.
Proof.
 unfold SourceSchedulerDeferredLock.finish;destruct(SourceSchedulerDeferredLock.active s)as[current|];destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s));try discriminate.
 destruct(who=?current);[|discriminate];destruct(SourceSchedulerMutex.unlock who(SourceSchedulerDeferredLock.mutex s))as[next|]eqn:Unlock;[|discriminate].
 intro Run;injection Run as Out;subst out;intros observer Different;exact(SourceSchedulerMutexCallerFrames.unlocked _ who next Unlock observer Different).
Qed.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Lemma tail_acquiring s program event out next observer:SourceSchedulerDeferredTailCaller.Step V who s program event out next->observer<>who->
 SourceSchedulerQueueActorRebase.Acquiring V observer s->SourceSchedulerQueueActorRebase.Acquiring V observer out.
Proof.
 intros Run Different Before;destruct Run as[s next out Call|s next out Call].
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))as[result|]eqn:Finish;[|discriminate].
   injection Call as Out;subst out;change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex result)observer=SourceSchedulerMutex.Acquiring).
   rewrite(finished who _ result Finish observer Different);exact Before.
 - destruct Call as[s sleeper result Wake|s Empty];[eapply SourceSchedulerMutexCallerFrames.acquiring;[exact Wake|exact Before]|exact Before].
Qed.
Theorem other_acquiring hash base gate ds jobs s out observer:observer<>who->SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorRebase.Acquiring V observer(SourceSchedulerDeferredCallerState.shared V s)->
 SourceSchedulerQueueActorRebase.Acquiring V observer(SourceSchedulerDeferredCallerState.shared V out).
Proof.
 intros Different Run;destruct Run as[s out Actual Same|s next raw At Call|s records next raw At Permit Call|s next raw At Permit Call|s op next raw At Permit Call|s next result At Call|s next result At Call|s program event out next Call|s kept records next out Idle Own Layout Entry|s next out Idle Own Entry];intro Before.
 - rewrite Same;exact Before.
 - exact Before.
 - exact Before.
 - exact Before.
 - exact Before.
 - change(SourceSchedulerMutex.threads result observer=SourceSchedulerMutex.Acquiring).
   rewrite(SourceSchedulerMutexCallerFrames.requested _ who result Call observer Different);exact Before.
 - change(SourceSchedulerMutex.threads result observer=SourceSchedulerMutex.Acquiring).
   rewrite(SourceSchedulerMutexCallerFrames.acquired _ who result Call observer Different);exact Before.
 - eapply tail_acquiring;[exact Call|exact Different|exact Before].
 - unfold SourceSchedulerRawDeferredEntry.enqueue in Entry;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
   injection Entry as Out;subst out;exact Before.
 - unfold SourceSchedulerRawDeferredEntry.pop in Entry;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[result answer]|];[|discriminate].
   injection Entry as Out;subst out;exact Before.
Qed.
End Payload.
End SourceSchedulerQueueActorMutexFrames.
Print Assumptions SourceSchedulerQueueActorMutexFrames.other_acquiring.
