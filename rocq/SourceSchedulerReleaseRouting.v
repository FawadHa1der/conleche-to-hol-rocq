(** The actual release first/rest branch and commit deferRecord branch.
    Empty and singleton release buffers perform no queue operation; a
    longer buffer enqueues its exact tail before returning the first. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerReadyBuffers SourceSchedulerBufferQueue
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceSchedulerReadyRecords.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerReleaseRouting.
Section Payload.
Context(V:Type).
Definition finish caller owner(s:SourceSchedulerRoutedState.State V):=match SourceSchedulerRoutedState.buffers V s owner with
 |[]=>Some(s,None)
 |first::rest=>match rest with
   |[]=>Some(s,Some first)
   |_=>match SourceDeferredRefCalls.enqueue caller rest(SourceSchedulerRoutedState.refs V s)with
     |None=>None|Some out=>Some(SourceSchedulerRoutedState.queue_update V s(rest++SourceSchedulerRoutedState.queued V s)(SourceSchedulerReadyBuffers.set(SourceSchedulerRoutedState.buffers V s)owner[first])
       (SourceDeferredTreeBatch.run rest(SourceSchedulerRoutedState.tree V s))out,Some first)end end end.
Definition defer caller owner(s:SourceSchedulerRoutedState.State V):=match SourceSchedulerRoutedState.buffers V s owner with
 |[key]=>match SourceDeferredRefCalls.enqueue caller[key](SourceSchedulerRoutedState.refs V s)with
  |None=>None|Some out=>Some(SourceSchedulerRoutedState.queue_update V s(key::SourceSchedulerRoutedState.queued V s)(SourceSchedulerReadyBuffers.set(SourceSchedulerRoutedState.buffers V s)owner[])
    (SourceDeferredTreeBatch.run[key](SourceSchedulerRoutedState.tree V s))out)end
 |_=>None end.
Definition consume owner(s:SourceSchedulerRoutedState.State V):=SourceSchedulerRoutedState.queue_update V s(SourceSchedulerRoutedState.queued V s)(SourceSchedulerReadyBuffers.set(SourceSchedulerRoutedState.buffers V s)owner[])(SourceSchedulerRoutedState.tree V s)(SourceSchedulerRoutedState.refs V s).
Theorem finished hash base gate ds jobs caller owner s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->exists out,
 finish caller owner s=Some(out,hd_error(SourceSchedulerRoutedState.buffers V s owner)) /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs out /\
 SourceSchedulerRoutedState.buffers V out owner=firstn 1(SourceSchedulerRoutedState.buffers V s owner).
Proof.
 intros Before;pose proof(proj2 Before)as Queue;unfold finish;destruct(SourceSchedulerRoutedState.buffers V s owner)as[|first rest]eqn:Local.
 - exists s;split;[reflexivity|split;[exact Before|exact Local]].
 - destruct rest as[|second rest].
   + exists s;split;[reflexivity|split;[exact Before|exact Local]].
   + destruct(SourceSchedulerBufferQueue.release_tail caller owner _ _ _ _ _ first(second::rest)Queue Local)as[after[Run Valid]].
     rewrite Run;eexists;split;[reflexivity|split].
     * eapply SourceSchedulerRoutedState.queue_updated;[exact Before|exact Valid].
     * cbn[SourceSchedulerRoutedState.queue_update SourceSchedulerRoutedState.buffers firstn];rewrite SourceSchedulerReadyBuffers.same;reflexivity.
Qed.
Theorem deferred hash base gate ds jobs caller owner s key:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.buffers V s owner=[key]->exists out,
 defer caller owner s=Some out /\ SourceSchedulerRoutedState.Valid V hash base gate ds jobs out /\ SourceSchedulerRoutedState.buffers V out owner=[] /\ SourceSchedulerRoutedState.queued V out=key::SourceSchedulerRoutedState.queued V s.
Proof.
 intros Before Local;destruct(SourceSchedulerBufferQueue.commit_continuation caller owner _ _ _ _ _ key(proj2 Before)Local)as[after[Run Valid]].
 unfold defer;rewrite Local,Run;eexists;split;[reflexivity|split;[eapply SourceSchedulerRoutedState.queue_updated;[exact Before|exact Valid]|split]].
 - cbn[SourceSchedulerRoutedState.queue_update SourceSchedulerRoutedState.buffers];apply SourceSchedulerReadyBuffers.same.
 - reflexivity.
Qed.
Theorem consumed hash base gate ds jobs owner s:SourceSchedulerRoutedState.Valid V hash base gate ds jobs s->SourceSchedulerRoutedState.Valid V hash base gate ds jobs(consume owner s).
Proof.
 intro Before;apply SourceSchedulerRoutedState.queue_updated;[exact Before|apply SourceSchedulerBufferQueue.discarded;[exact(proj2 Before)|constructor|intros key Member;contradiction]].
Qed.
End Payload.
End SourceSchedulerReleaseRouting.
Print Assumptions SourceSchedulerReleaseRouting.finished.
Print Assumptions SourceSchedulerReleaseRouting.deferred.
