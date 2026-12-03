(** Owner-selected strengthening of SourceSchedulerQueueActorEnqueueCallFrame.
    The existing constructive witnesses and literal instructions are retained;
    the new trace records their owner before projection to generic execution.
    Source-only draft: no compilation or kernel check has yet run. *)
(** Complete literal enqueue and pop calls in simultaneous execution.
    Pop uses the actual retained unlocked count read, including its zero
    fast path. Positive reads request/acquire the mutex and execute the
    actual critical section; enqueue also performs every notification. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorExecution SourceSchedulerQueueActorPaths
 SourceSchedulerQueueActorPhysicalHistory SourceSchedulerQueueActorReadProgress SourceSchedulerQueueActorLockProgress
 SourceSchedulerQueueActorTreeTicks SourceSchedulerQueueActorCriticalComplete SourceSchedulerQueueActorTailProgress
 SourceSchedulerQueueActorMutexProtocol SourceSchedulerQueueActorMutexExecution SourceSchedulerQueueCriticalComplete
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerMutex SourceSchedulerMutexFinite SourceSchedulerDeferredLock
 SourceDeferredTreeModifyOnly SourceDeferredCallerProgram SourceSchedulerTreeFramedComplete.
From ConLeche Require Import SourceSchedulerQueueActorEnqueueFrames SourceSchedulerQueueActorEnqueueCriticalFrame SourceSchedulerQueueActorPopFrames.
From ConLeche Require Import SourceSchedulerReleaseQueueTrace
 SourceSchedulerReleaseQueueCritical
 SourceSchedulerReleaseQueueLock
 SourceSchedulerReleaseQueueTreeTicks.
Unset Implicit Arguments.
Module SourceSchedulerReleaseQueueEnqueue.
Section Payload.
Context(V:Type)(who:nat).
Theorem enqueue hash base gate ds jobs s kept records answer notices:
 SourceSchedulerQueueActorState.Valid V hash base gate ds jobs s->SourceSchedulerQueueActorState.Quiet V s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerQueueActorExecution.raw V s)->SourceSchedulerQueueActorMutexProtocol.Valid V who(SourceSchedulerQueueActorState.caller V who s)->
 SourceSchedulerQueueActorState.actors V s who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.enqueue records answer notices)->SourceSchedulerMutexFinite.Good(SourceSchedulerDeferredLock.mutex(SourceSchedulerReleaseQueueTreeTicks.stage V s))->
 SourceSchedulerMutex.owner(SourceSchedulerQueueActorMutexProtocol.mutex V(SourceSchedulerQueueActorState.shared V s))=None->SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V s))who=kept++records->exists out,
 SourceSchedulerReleaseQueueTrace.Runs V who hash base gate ds jobs s out /\ SourceSchedulerQueueActorState.Valid V hash base gate ds jobs out /\ SourceSchedulerQueueActorState.Quiet V out /\ SourceSchedulerQueueActorState.actors V out who=SourceSchedulerQueueActorState.Ready(SourceDeferredCallerProgram.Return answer) /\ SourceSchedulerQueueActorEnqueueFrames.Frame V who kept s out /\ SourceSchedulerMutex.owner(SourceSchedulerQueueActorTailProgress.mutex V out)=None.
Proof.
 intros Valid Quiet Only Protocol At Finite Free Layout.
 destruct(SourceSchedulerReleaseQueueLock.complete V who hash base gate ds jobs s(SourceSchedulerQueueCriticalComplete.enqueue records answer notices)Valid Quiet Protocol At Free)
 as[locked[LockRun[LockValid[LockQuiet[LockAt[Idle[Own[Refs[Routing Others]]]]]]]]].
 pose proof(SourceSchedulerReleaseQueueTrace.only V who hash base gate ds jobs s locked LockRun Valid Quiet Only)as LockOnly.
 pose proof(SourceSchedulerReleaseQueueTrace.finite_history V who hash base gate ds jobs s locked LockRun Valid Quiet Finite)as LockFinite.
 assert(LockLayout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V(SourceSchedulerQueueActorState.shared V locked))who=kept++records)by(rewrite Routing;exact Layout).
 destruct(SourceSchedulerReleaseQueueCritical.enqueued V who hash base gate ds jobs locked kept records answer notices LockValid LockQuiet LockOnly LockAt LockFinite Idle Own LockLayout)
 as[out[Critical[After[Ready[OutAt[Frame Owner]]]]]].
 exists out;split;[eapply SourceSchedulerReleaseQueueTrace.append;[exact LockRun|exact Critical]|split;[exact After|split;[exact Ready|split;[exact OutAt|]]]].
 split;[|exact Owner].
 eapply SourceSchedulerQueueActorEnqueueFrames.before;[apply SourceSchedulerQueueActorPopFrames.routing;exact Routing|exact Frame].
Qed.
End Payload.
End SourceSchedulerReleaseQueueEnqueue.
Print Assumptions SourceSchedulerReleaseQueueEnqueue.enqueue.
