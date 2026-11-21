(** Initialized caller histories derive the reference, ownership and finite
    notification invariants needed by complete literal queue calls. Free
    mutex/request eligibility and source release-buffer placement remain
    the explicit scheduling boundary for the enclosing actor proof. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerQueueCallsComplete SourceSchedulerLockFramedProgress SourceSchedulerActorQuiet
 SourceSchedulerTailFramedProgress SourceSchedulerMutexFinite SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceSchedulerDeferredEntryCalls SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly SourceSchedulerRawDeferredState
 SourceSchedulerRoutedState SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerExecution
 SourceSchedulerReadyMonotone SourceDeferredCallerProgram.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReachableQueueCalls.
Section Payload.
Context(V:Type)(who:nat).
Definition mutex(s:SourceSchedulerRawDeferredState.State V):=SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)).
Theorem facts hash base gate ds jobs initial s program:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s program)->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s /\ SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s) /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s program) /\ SourceSchedulerMutexFinite.Good(mutex s).
Proof.
 intro Run;destruct(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs _ _
 (SourceSchedulerActorQuiet.projection V who hash base gate ds jobs _ _ Run)(SourceSchedulerDeferredCallerState.initialized V who hash base gate ds jobs initial))as[Valid[Physical Trace]].
 split;[exact Valid|split;[exact(SourceSchedulerDeferredEntryCalls.reachable V hash base gate ds jobs s Physical)|split]].
 - eapply SourceSchedulerActorQuiet.history;[exact Run|apply SourceSchedulerActorQuiet.initialized].
 - exact(SourceSchedulerTailFramedProgress.finite_initialized V who hash base gate ds jobs initial s program Run).
Qed.
Theorem enqueue hash base gate ds jobs initial s kept records answer notices:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.enqueue records answer notices))->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=kept++records->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.enqueue records answer notices))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return answer)).
Proof.
 intros Run Free Available Layout;destruct(facts hash base gate ds jobs initial s _ Run)as[Valid[Only[Quiet Finite]]].
 eapply SourceSchedulerQueueCallsComplete.enqueue;[exact Valid|exact Only|exact Quiet|exact Finite|exact Free|exact Available|exact Layout].
Qed.
Theorem pop hash base gate ds jobs initial s:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->exists out result,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s SourceDeferredCallerProgram.pop)(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result)) /\
 forall key,result=Some key->In key(SourceSchedulerReadyMonotone.Ready V(SourceSchedulerRawDeferredState.routing V out)).
Proof.
 intros Run Free Available;destruct(facts hash base gate ds jobs initial s _ Run)as[Valid[Only[Quiet Finite]]].
 eapply SourceSchedulerQueueCallsComplete.pop_ready;[exact Valid|exact Only|exact Quiet|exact Free|exact Available].
Qed.
Theorem defer hash base gate ds jobs initial s key:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.defer key))->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=[key]->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return None)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.defer key))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return None)).
Proof. intros Run Free Available Layout;exact(enqueue hash base gate ds jobs initial s[][key]None 1 Run Free Available Layout). Qed.
Theorem release hash base gate ds jobs initial s local:
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs
 (SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerRawDeferredState.initial V hash base gate ds jobs)initial)
 (SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.release local))->
 SourceSchedulerMutex.owner(mutex s)=None->SourceSchedulerLockFramedProgress.Ready who(mutex s)->
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who=local->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(hd_error local))) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.release local))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(hd_error local))).
Proof.
 intros Run Free Available Layout;destruct local as[|first[|second rest]].
 - destruct(facts hash base gate ds jobs initial s _ Run)as[Valid[Only[Quiet Finite]]];exists s;split;[exact Valid|split;[exact Quiet|constructor]].
 - destruct(facts hash base gate ds jobs initial s _ Run)as[Valid[Only[Quiet Finite]]];exists s;split;[exact Valid|split;[exact Quiet|constructor]].
 - exact(enqueue hash base gate ds jobs initial s[first](second::rest)(Some first)(length(second::rest))Run Free Available Layout).
Qed.
End Payload.
End SourceSchedulerReachableQueueCalls.
Print Assumptions SourceSchedulerReachableQueueCalls.pop.
Print Assumptions SourceSchedulerReachableQueueCalls.release.
