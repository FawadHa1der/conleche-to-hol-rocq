(** Source release-tail and commit-continuation enqueues obtain their
    freshness from local routing ownership. The actual tree/count calls
    preserve queue size agreement without a supplied Fresh premise. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerReadyBuffers SourceSchedulerBufferTransfer SourceDeferredQueueOwnership
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceDeferredTreeValues SourceTreeCore.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerBufferQueue.
Definition Valid ready queued buffers tree refs:=SourceSchedulerReadyBuffers.Valid ready queued buffers /\ SourceDeferredQueueOwnership.Own queued tree refs.
Theorem initialized:Valid[][]SourceSchedulerReadyBuffers.initial Leaf SourceDeferredRefCalls.initial.
Proof. split;[apply SourceSchedulerReadyBuffers.initialized|apply SourceDeferredQueueOwnership.initial]. Qed.
Theorem received ready queued buffers tree refs owner key:Valid ready queued buffers tree refs->~In key ready->
 Valid(ready++[key])queued(SourceSchedulerReadyBuffers.set buffers owner(buffers owner++[key]))tree refs.
Proof. intros[Buffers Queue]Fresh;split;[apply SourceSchedulerReadyBuffers.appended;assumption|exact Queue]. Qed.
Theorem discarded ready queued buffers tree refs owner kept:Valid ready queued buffers tree refs->NoDup kept->incl kept(buffers owner)->
 Valid ready queued(SourceSchedulerReadyBuffers.set buffers owner kept)tree refs.
Proof. intros[Buffers Queue]Unique Included;split;[apply SourceSchedulerReadyBuffers.shrunk;assumption|exact Queue]. Qed.
Theorem enqueue caller owner ready queued buffers tree refs kept records:Valid ready queued buffers tree refs->buffers owner=kept++records->exists out,
 SourceDeferredRefCalls.enqueue caller records refs=Some out /\
 Valid ready(records++queued)(SourceSchedulerReadyBuffers.set buffers owner kept)(SourceDeferredTreeBatch.run records tree)out.
Proof.
 intros[Buffers Queue]Layout;destruct(SourceSchedulerBufferTransfer.moved ready queued buffers owner kept records Buffers Layout)as[Moved Fresh].
 destruct(SourceDeferredQueueOwnership.enqueue caller records queued tree refs Queue Fresh)as[out[Run Own]].
 exists out;split;[exact Run|split;assumption].
Qed.
Theorem release_tail caller owner ready queued buffers tree refs first rest:Valid ready queued buffers tree refs->
 buffers owner=first::rest->exists out,SourceDeferredRefCalls.enqueue caller rest refs=Some out /\
 Valid ready(rest++queued)(SourceSchedulerReadyBuffers.set buffers owner[first])(SourceDeferredTreeBatch.run rest tree)out.
Proof. intros Before Layout;eapply enqueue;[exact Before|exact Layout]. Qed.
Theorem commit_continuation caller owner ready queued buffers tree refs key:Valid ready queued buffers tree refs->
 buffers owner=[key]->exists out,SourceDeferredRefCalls.enqueue caller[key]refs=Some out /\
 Valid ready(key::queued)(SourceSchedulerReadyBuffers.set buffers owner[])(SourceDeferredTreeBatch.run[key]tree)out.
Proof. intros Before Layout;eapply enqueue with(kept:=[])(records:=[key]);[exact Before|exact Layout]. Qed.
Theorem pop caller ready queued buffers tree refs:Valid ready queued buffers tree refs->exists out,
 SourceDeferredRefCalls.pop caller refs=Some(out,fst(SourceDeferredTreeValues.pop tree)) /\
 Valid ready queued buffers(snd(SourceDeferredTreeValues.pop tree))out /\
 match fst(SourceDeferredTreeValues.pop tree)with None=>True|Some key=>In key ready end.
Proof.
 intros[Buffers Queue];destruct(SourceDeferredQueueOwnership.pop caller queued tree refs Queue)as[out[Run[Own Present]]].
 exists out;split;[exact Run|split;[split;assumption|]].
 destruct(fst(SourceDeferredTreeValues.pop tree))as[key|];[exact(proj1(proj2(proj2 Buffers))key Present)|exact I].
Qed.
End SourceSchedulerBufferQueue.
Print Assumptions SourceSchedulerBufferQueue.release_tail.
Print Assumptions SourceSchedulerBufferQueue.commit_continuation.
