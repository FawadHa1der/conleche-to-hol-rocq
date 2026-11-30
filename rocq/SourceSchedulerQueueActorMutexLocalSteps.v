(** Actual lock request/acquisition and source unlock/notification preserve
    the private program's mutex protocol. Reference reply resumption keeps
    the same mode, using the actual retained continuation. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorMutexProtocol SourceSchedulerReferenceCallerLockGrammar
 SourceDeferredCallerLockGrammar SourceDeferredCallerProgram SourceSchedulerDeferredCallerState
 SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller
 SourceSchedulerDeferredLockCaller SourceSchedulerDeferredTailCaller SourceSchedulerMutexCallerFrames
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceDeferredConcurrentRefs SourceDeferredCriticalStages.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorMutexLocalSteps.
Lemma acquired who s out:SourceSchedulerMutex.acquire who s=Some out->SourceSchedulerMutex.threads out who=SourceSchedulerMutex.Held.
Proof.
 unfold SourceSchedulerMutex.acquire;destruct(SourceSchedulerMutex.owner s);destruct(SourceSchedulerMutex.threads s who);try discriminate;
 intro Run;injection Run as Out;subst out;cbn[SourceSchedulerMutex.claim SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same.
Qed.
Lemma released who s out:SourceSchedulerMutex.unlock who s=Some out->SourceSchedulerMutex.threads out who=SourceSchedulerMutex.Released.
Proof.
 unfold SourceSchedulerMutex.unlock;destruct(SourceSchedulerMutex.owner s)as[current|];destruct(SourceSchedulerMutex.threads s who);try discriminate;
 destruct(who=?current);try discriminate;intro Run;injection Run as Out;subst out;cbn[SourceSchedulerMutex.leave SourceSchedulerMutex.threads];apply SourceSchedulerMutex.same.
Qed.
Lemma finished who s out:SourceSchedulerDeferredLock.finish who s=Some out->SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex out)who=SourceSchedulerMutex.Released.
Proof.
 unfold SourceSchedulerDeferredLock.finish;destruct(SourceSchedulerDeferredLock.active s)as[current|];destruct(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s));try discriminate.
 destruct(who=?current);[|discriminate];destruct(SourceSchedulerMutex.unlock who(SourceSchedulerDeferredLock.mutex s))as[next|]eqn:Unlock;[|discriminate].
 intro Run;injection Run as Out;subst out;exact(released who _ next Unlock).
Qed.
Section Payload.
Context(V:Type)(who:nat).
Theorem read hash base gate ds jobs s out:
 SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountReadCaller.shared V out)=SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountReadCaller.shared V s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Reading V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Reading V out).
Proof.
 intros Run Same[mode[Typed Phase]];exists mode;split;[eapply SourceSchedulerReferenceCallerLockGrammar.read;[exact Run|exact Typed]|cbn[SourceSchedulerDeferredCallerState.shared];rewrite Same;exact Phase].
Qed.
Theorem tree hash base gate ds jobs s out:
 SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerTreeModifyCaller.shared V out)=SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerTreeModifyCaller.shared V s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Tree V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Tree V out).
Proof.
 intros Run Same[mode[Typed Phase]];exists mode;split;[eapply SourceSchedulerReferenceCallerLockGrammar.tree;[exact Run|exact Typed]|cbn[SourceSchedulerDeferredCallerState.shared];rewrite Same;exact Phase].
Qed.
Theorem count hash base gate ds jobs s out:
 SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountModifyCaller.shared V out)=SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerCountModifyCaller.shared V s)->
 SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Counting V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Counting V out).
Proof.
 intros Run Same[mode[Typed Phase]];exists mode;split;[eapply SourceSchedulerReferenceCallerLockGrammar.count;[exact Run|exact Typed]|cbn[SourceSchedulerDeferredCallerState.shared];rewrite Same;exact Phase].
Qed.
Theorem lock hash base gate ds jobs s out:
 SourceSchedulerDeferredLockCaller.Step V who hash base gate ds jobs s out->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Locking V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerDeferredCallerState.Locking V out).
Proof.
 intro Run;destruct Run as[s next mutex At Call|s next Actual Frame|s next mutex At Call].
 - cbn[SourceSchedulerQueueActorMutexProtocol.Valid];rewrite At;intro Before;split.
   + exact(SourceSchedulerQueueActorMutexProtocol.lock_next next _ Before).
   + exact(SourceSchedulerDeferredLockCaller.requested who _ mutex Call).
 - cbn[SourceSchedulerQueueActorMutexProtocol.Valid SourceSchedulerDeferredLockCaller.control SourceSchedulerDeferredLockCaller.shared];intro Before.
   change(SourceSchedulerQueueActorMutexProtocol.phase V who next=SourceSchedulerQueueActorMutexProtocol.phase V who(SourceSchedulerDeferredLockCaller.shared V s))in Frame;rewrite Frame;exact Before.
 - cbn[SourceSchedulerQueueActorMutexProtocol.Valid];rewrite At;intros[Typed Phase];exists SourceDeferredCallerLockGrammar.Held;split;[exact Typed|exact(acquired who _ mutex Call)].
Qed.
Theorem tail s program event out next:
 SourceSchedulerDeferredTailCaller.Step V who s program event out next->SourceSchedulerQueueActorMutexProtocol.Running program(SourceSchedulerQueueActorMutexProtocol.phase V who s)->SourceSchedulerQueueActorMutexProtocol.Running next(SourceSchedulerQueueActorMutexProtocol.phase V who out).
Proof.
 intro Run;destruct Run as[s next out Call|s next out Call];intros[mode[Typed Phase]];inversion Typed;subst.
 - exists SourceDeferredCallerLockGrammar.Free;split;[assumption|right].
   unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))as[result|]eqn:Finish;[|discriminate].
   injection Call as Out;subst out;exact(finished who _ result Finish).
 - exists SourceDeferredCallerLockGrammar.Free;split;[assumption|].
   destruct Call as[s sleeper result Wake|s Empty];[|exact Phase].
   change(SourceSchedulerQueueActorMutexProtocol.ModePhase SourceDeferredCallerLockGrammar.Free(SourceSchedulerMutex.threads result who)).
   rewrite(SourceSchedulerMutexCallerFrames.woke _ sleeper result Wake who);[exact Phase|].
   change(SourceSchedulerQueueActorMutexProtocol.phase V who s<>SourceSchedulerMutex.Sleeping);destruct Phase as[Phase|Phase];rewrite Phase;discriminate.
Qed.
End Payload.
End SourceSchedulerQueueActorMutexLocalSteps.
Print Assumptions SourceSchedulerQueueActorMutexLocalSteps.lock.
Print Assumptions SourceSchedulerQueueActorMutexLocalSteps.tail.
