(** Exact retained release buffer and dependency data after a literal enqueue.
    Entry transfers the specified tail to the shared queue; later physical
    tree/count/unlock/notification steps preserve the retained head. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredEntry SourceDeferredTransactionRouting SourceSchedulerReadyBuffers
 SourceSchedulerQueueActorState SourceSchedulerQueueActorPopFrames SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorEnqueueFrames.
Section Payload.
Context(V:Type).
Definition Raw who kept(s out:SourceSchedulerRawDeferredState.State V):=
 SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V out)=SourceSchedulerRoutedState.scheduler V(SourceSchedulerRawDeferredState.routing V s) /\
 SourceSchedulerRoutedState.buffers V(SourceSchedulerRawDeferredState.routing V out)who=kept /\
 SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V out)=SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V s).
Definition Frame who kept s out:=Raw who kept(SourceSchedulerQueueActorState.shared V s)(SourceSchedulerQueueActorState.shared V out).
Theorem entry who kept records s out:
 SourceSchedulerRawDeferredEntry.enqueue V who kept records s=Some out->Raw who kept s out.
Proof.
 unfold SourceSchedulerRawDeferredEntry.enqueue,SourceDeferredTransactionRouting.enqueue.
 destruct(SourceDeferredRefCalls.enqueue who records(SourceSchedulerRoutedState.refs V(SourceSchedulerRawDeferredState.routing V s)));try discriminate.
 intro Call;injection Call as Equal;subst out;split;[reflexivity|split;[apply SourceSchedulerReadyBuffers.same|reflexivity]].
Qed.
Theorem after who kept s mid out:Frame who kept s mid->SourceSchedulerQueueActorPopFrames.Frame V mid out->Frame who kept s out.
Proof.
 intros[A[B C]][D[E F]];split;[rewrite D;exact A|split;[rewrite E;exact B|rewrite F;exact C]].
Qed.
Theorem before who kept s mid out:SourceSchedulerQueueActorPopFrames.Frame V s mid->Frame who kept mid out->Frame who kept s out.
Proof.
 intros[A[B C]][D[E F]];split;[rewrite D;exact A|split;[exact E|rewrite F;exact C]].
Qed.
End Payload.
End SourceSchedulerQueueActorEnqueueFrames.
Print Assumptions SourceSchedulerQueueActorEnqueueFrames.entry.
