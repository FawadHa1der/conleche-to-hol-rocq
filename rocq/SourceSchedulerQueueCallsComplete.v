(** Complete literal queue calls when the source caller can request a
    free mutex. Pop includes its unlocked count read and fast-zero branch;
    the positive branch uses the actual later tree result. Native mutex
    implementation and progress of competing actors remain separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueCriticalComplete SourceSchedulerLockFramedProgress SourceSchedulerReadFramedProgress
 SourceSchedulerCountFramedProgress SourceSchedulerTailFramedProgress SourceSchedulerActorQuiet SourceSchedulerFramedEntry
 SourceSchedulerMutexFinite SourceSchedulerMutex SourceSchedulerDeferredLock SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly
 SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerTreeFramedComplete SourceSchedulerCallerResultTrace SourceSchedulerReadyMonotone
 SourceSchedulerDeferredCallerState SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerQueueCallsComplete.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Theorem enqueue hash base gate ds jobs s kept records answer notices:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.enqueue records answer notices))->
 SourceSchedulerMutexFinite.Good(mutex s)->SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.enqueue records answer notices))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)).
Proof.
 intros Valid Only Quiet Finite Free Available Layout.
 destruct(SourceSchedulerLockFramedProgress.complete V who hash base gate ds jobs s(SourceSchedulerQueueCriticalComplete.enqueue records answer notices)Valid Quiet Free Available)
 as[locked[LockedValid[LockedQuiet[Idle[Own[Refs[Routing LockRun]]]]]]].
 assert(LockedOnly:SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V locked))by(unfold SourceDeferredTreeModifyOnly.Only;rewrite(proj1 Refs);exact Only).
 assert(LockedLayout:SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V locked)who=kept++records)by(rewrite Routing;exact Layout).
 pose proof(SourceSchedulerTailFramedProgress.finite_history V who hash base gate ds jobs _ _ _ _ LockRun Valid Finite)as LockedFinite.
 destruct(SourceSchedulerQueueCriticalComplete.enqueued V who hash base gate ds jobs locked kept records answer notices LockedValid LockedOnly LockedQuiet LockedFinite Idle Own LockedLayout)
 as[out[After[Ready CriticalRun]]].
 exists out;split;[exact After|split;[exact Ready|eapply SourceSchedulerCountFramedProgress.append;[exact LockRun|exact CriticalRun]]].
Qed.
Theorem pop hash base gate ds jobs s:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->exists out result,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result)).
Proof.
 intros Valid Only Quiet Free Available.
 destruct(SourceSchedulerReadFramedProgress.complete V who hash base gate ds jobs s
 (fun value=>if value=?0 then SourceDeferredCallerProgram.Return None else SourceDeferredCallerProgram.Lock SourceSchedulerQueueCriticalComplete.pop)Valid Quiet)
 as[read[result[ReadValid[ReadQuiet[Stable ReadRun]]]]].
 destruct(result=?0)eqn:Zero.
 - exists read,None;split;[exact ReadValid|split;[exact ReadQuiet|exact ReadRun]].
 - assert(ReadFree:SourceSchedulerMutex.owner(mutex read)=None)by(unfold mutex;rewrite(proj1 Stable);exact Free).
   assert(ReadAvailable:SourceSchedulerLockFramedProgress.Ready who(mutex read))by(unfold mutex;rewrite(proj1 Stable);exact Available).
   assert(ReadOnly:SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V read))by(unfold SourceDeferredTreeModifyOnly.Only;rewrite(proj2(proj2(proj2 Stable)));exact Only).
   destruct(SourceSchedulerLockFramedProgress.complete V who hash base gate ds jobs read SourceSchedulerQueueCriticalComplete.pop ReadValid ReadQuiet ReadFree ReadAvailable)
   as[locked[LockedValid[LockedQuiet[Idle[Own[Refs[Routing LockRun]]]]]]].
   assert(LockedOnly:SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V locked))by(unfold SourceDeferredTreeModifyOnly.Only;rewrite(proj1 Refs);exact ReadOnly).
   destruct(SourceSchedulerQueueCriticalComplete.popped V who hash base gate ds jobs locked LockedValid LockedOnly LockedQuiet Idle Own)
   as[out[After[Ready CriticalRun]]].
   exists out,(SourceSchedulerTreeFramedComplete.selected V locked);split;[exact After|split;[exact Ready|]].
   eapply SourceSchedulerCountFramedProgress.append;[exact ReadRun|].
   eapply SourceSchedulerCountFramedProgress.append;[exact LockRun|exact CriticalRun].
Qed.
Theorem pop_ready hash base gate ds jobs s:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->exists out result,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result)) /\
 forall key,result=Some key->In key(SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V out)).
Proof.
 intros Valid Only Quiet Free Available;destruct(pop hash base gate ds jobs s Valid Only Quiet Free Available)as[out[result[After[Ready Run]]]].
 exists out,result;split;[exact After|split;[exact Run|intros key Result;subst result]].
 eapply SourceSchedulerCallerResultTrace.pop_ready;[exact Valid|exact(SourceSchedulerActorQuiet.projection V who hash base gate ds jobs _ _ Run)].
Qed.
End Payload.
End SourceSchedulerQueueCallsComplete.
Print Assumptions SourceSchedulerQueueCallsComplete.enqueue.
Print Assumptions SourceSchedulerQueueCallsComplete.pop_ready.
