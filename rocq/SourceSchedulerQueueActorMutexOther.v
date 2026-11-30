(** Commands by a different actor preserve each awake caller's mutex
    phase. A queue caller cannot be a sleeper by its private protocol,
    so notification does not require a supplied observer-frame premise. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexCommands
 SourceSchedulerQueueActorMutexFrames SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState
 SourceSchedulerMutexCallerFrames SourceSchedulerMutex SourceSchedulerDeferredLock SourceSchedulerDeferredCallerState
 SourceSchedulerDeferredTailCaller SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish
 SourceSchedulerRawDeferredEntry SourceDeferredConcurrentRefs SourceDeferredTransactionRouting SourceSchedulerRoutedQueue.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexOther.
Section Payload.
Context(V:Type)(who:nat).
Lemma tail s program event out next observer:
 SourceSchedulerDeferredTailCaller.Step V who s program event out next->observer<>who->SourceSchedulerQueueActorMutexProtocol.phase V observer s<>SourceSchedulerMutex.Sleeping->
 SourceSchedulerQueueActorMutexProtocol.phase V observer out=SourceSchedulerQueueActorMutexProtocol.phase V observer s.
Proof.
 intros Run Different Awake;destruct Run as[s next out Call|s next out Call].
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))as[result|]eqn:Finish;[|discriminate].
   injection Call as Out;subst out;exact(SourceSchedulerQueueActorMutexFrames.finished who _ result Finish observer Different).
 - destruct Call as[s sleeper result Wake|s Empty];[exact(SourceSchedulerMutexCallerFrames.woke _ sleeper result Wake observer Awake)|reflexivity].
Qed.
Theorem phase hash base gate ds jobs s out observer:
 observer<>who->SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerDeferredCallerState.shared V s)<>SourceSchedulerMutex.Sleeping->
 SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerDeferredCallerState.shared V out)=SourceSchedulerQueueActorMutexProtocol.phase V observer(SourceSchedulerDeferredCallerState.shared V s).
Proof.
 intros Different Run;destruct Run as[s out Actual Same|s next raw At Call|s records next raw At Permit Call|s next raw At Permit Call|s op next raw At Permit Call|s next result At Call|s next result At Call|s program event out next Call|s kept records next out Idle Own Layout Entry|s next out Idle Own Entry];intro Awake.
 - rewrite Same;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact(SourceSchedulerMutexCallerFrames.requested _ who result Call observer Different).
 - exact(SourceSchedulerMutexCallerFrames.acquired _ who result Call observer Different).
 - eapply tail;[exact Call|exact Different|exact Awake].
 - unfold SourceSchedulerRawDeferredEntry.enqueue in Entry;destruct(SourceDeferredTransactionRouting.enqueue V who who kept records(SourceSchedulerRawDeferredState.routing V s));[|discriminate].
   injection Entry as Out;subst out;reflexivity.
 - unfold SourceSchedulerRawDeferredEntry.pop in Entry;destruct(SourceSchedulerRoutedQueue.pop V who(SourceSchedulerRawDeferredState.routing V s))as[[result answer]|];[|discriminate].
   injection Entry as Out;subst out;reflexivity.
Qed.
Theorem selected hash base gate ds jobs s out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who s)out->
 (forall observer,SourceSchedulerQueueActorMutexProtocol.Valid V observer(SourceSchedulerQueueActorState.caller V observer s))->
 forall observer,SourceSchedulerQueueActorMutexProtocol.Valid V observer(SourceSchedulerQueueActorState.caller V observer(SourceSchedulerQueueActorState.select V who s out)).
Proof.
 intros Run Before observer;destruct(Nat.eq_dec observer who)as[Same|Different].
 - subst observer;rewrite SourceSchedulerQueueActorState.selected;eapply SourceSchedulerQueueActorMutexCommands.one;[exact Run|exact(Before who)].
 - rewrite(SourceSchedulerQueueActorState.other V who s out observer Different);apply SourceSchedulerQueueActorMutexProtocol.rebase;[|exact(Before observer)].
   rewrite SourceSchedulerQueueActorState.shared_caller;rewrite<-(SourceSchedulerQueueActorState.shared_caller V who s).
   eapply phase;[exact Different|exact Run|].
   pose proof(SourceSchedulerQueueActorMutexProtocol.not_sleeping V observer(SourceSchedulerQueueActorState.caller V observer s)(Before observer))as Awake.
   rewrite SourceSchedulerQueueActorState.shared_caller in Awake;rewrite SourceSchedulerQueueActorState.shared_caller;exact Awake.
Qed.
End Payload.
End SourceSchedulerQueueActorMutexOther.
Print Assumptions SourceSchedulerQueueActorMutexOther.selected.
