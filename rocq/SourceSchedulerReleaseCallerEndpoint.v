(** The composed release caller returns the actual first local ready
    key. Its source buffer supplies ready-history provenance; the worker
    continuation and commit deferral consume this boundary later. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceDeferredCallerResults SourceSchedulerDeferredCallerState
 SourceSchedulerDeferredCallerExecution SourceSchedulerRawDeferredState SourceSchedulerRoutedState SourceSchedulerReadyRecords.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseCallerEndpoint.
Section Payload.
Context(V:Type)(who:nat).
Theorem release_value hash base gate ds jobs s out result:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who)))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result))->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\ result=hd_error(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who).
Proof.
 intros Before Run;destruct(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs _ _ Run Before)as[After[Physical[events Program]]].
 split;[exact After|eapply SourceDeferredCallerResults.released;exact Program].
Qed.
Theorem release_origin hash base gate ds jobs s out key:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.release(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who)))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return(Some key)))->
 In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V s))).
Proof.
 intros Before Run;pose proof(proj2(release_value hash base gate ds jobs s out(Some key)Before Run))as Result.
 pose proof(proj1(proj2(proj1 Before)))as Buffers;destruct Buffers as[Unique[QueueUnique[QueueIn[Each Owned]]]].
 assert(Member:In key(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who)).
 {destruct(SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V s)who)as[|first rest]eqn:Local;[discriminate Result|].
  cbn[hd_error]in Result;injection Result as Equal;subst first;left;reflexivity. }
 exact(proj1(Owned who key Member)).
Qed.
Theorem defer_trace hash base gate ds jobs s out key result:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.defer key))(SourceSchedulerDeferredCallerState.Ready V out(SourceDeferredCallerProgram.Return result))->
 result=None /\ SourceDeferredCallerProgram.Runs(SourceDeferredCallerProgram.defer key)[SourceDeferredCallerProgram.Locked;SourceDeferredCallerProgram.Inserted[key];SourceDeferredCallerProgram.Added 1;SourceDeferredCallerProgram.Unlocked;SourceDeferredCallerProgram.Notified](SourceDeferredCallerProgram.Return result).
Proof.
 intros Before Run;destruct(SourceSchedulerDeferredCallerExecution.history V who hash base gate ds jobs _ _ Run Before)as[After[Physical[events Program]]].
 destruct(SourceDeferredCallerResults.deferred key events result Program)as[Result Events];split;[exact Result|rewrite<-Events;exact Program].
Qed.
End Payload.
End SourceSchedulerReleaseCallerEndpoint.
Print Assumptions SourceSchedulerReleaseCallerEndpoint.release_origin.
Print Assumptions SourceSchedulerReleaseCallerEndpoint.defer_trace.
