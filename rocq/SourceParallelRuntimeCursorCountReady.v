(** A cursor claim does not touch dependency counters, so availability
    for the subsequent source decrement follows from the entry state. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelRuntimeControlledCursor
 SourceParallelCallerMachine SourcePromiseCallerPhysical SourceParallelInstallBody
 SourceSchedulerControlledCursorClaim SourceSchedulerQueueActorReleaseEntry
 SourceSchedulerQueueActorCounterTicks SourceSchedulerGlobalState.
Unset Implicit Arguments.
Module SourceParallelRuntimeCursorCountReady.
Section Result.
Context(T:Type).
Theorem ready ds caller owner before after answer:
 SourceParallelRuntimeControlledCursor.Call T ds owner before after answer->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet caller
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T before))->
 SourceSchedulerQueueActorReleaseEntry.Ready SourceParallelInstallBody.Packet caller
  (SourcePromiseCallerPhysical.scheduler(SourceParallelCallerMachine.caller T after)).
Proof.
 intros[physical[Claim After]]Ready.
 destruct(SourceSchedulerControlledCursorClaim.frame SourceParallelInstallBody.Packet _ owner _ _ _ Claim)
  as[[Counts Rest]Records].
 subst after;intros key cell At;apply Ready with(key:=key).
 change(nth_error(SourceSchedulerGlobalState.counts SourceParallelInstallBody.Packet
  (SourceSchedulerQueueActorCounterTicks.scheduler SourceParallelInstallBody.Packet physical))key=Some cell)in At.
 rewrite Counts in At;exact At.
Qed.
End Result.
End SourceParallelRuntimeCursorCountReady.
Print Assumptions SourceParallelRuntimeCursorCountReady.ready.
