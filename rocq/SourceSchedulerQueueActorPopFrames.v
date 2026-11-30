(** popDeferred retains the complete dependency/cursor scheduler, all
    release buffers, and the counter receipt history. The physical tree
    and deferred-count references may change as the real pop executes. *)
From ConLeche Require Import SourceSchedulerRoutedState SourceSchedulerRoutedQueue SourceSchedulerRawDeferredState
 SourceSchedulerRawDeferredEntry SourceSchedulerQueueActorState SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorPopFrames.
Module R:=SourceSchedulerRoutedState.
Module S:=SourceSchedulerRawDeferredState.
Module AS:=SourceSchedulerQueueActorState.
Section Payload.
Context(V:Type).
Definition Raw(s out:S.State V):=
 R.scheduler V(S.routing V out)=R.scheduler V(S.routing V s) /\
 R.buffers V(S.routing V out)=R.buffers V(S.routing V s) /\ R.receipts V(S.routing V out)=R.receipts V(S.routing V s).
Definition Frame s out:=Raw(AS.shared V s)(AS.shared V out).
Theorem raw_refl s:Raw s s.
Proof. split;[reflexivity|split;reflexivity]. Qed.
Theorem raw_trans s mid out:Raw s mid->Raw mid out->Raw s out.
Proof. intros[A[B C]][D[E F]];split;[rewrite D;exact A|split;[rewrite E;exact B|rewrite F;exact C]]. Qed.
Theorem routing s out:S.routing V out=S.routing V s->Raw s out.
Proof. intro Same;unfold Raw;rewrite Same;split;[reflexivity|split;reflexivity]. Qed.
Theorem entry who s out:SourceSchedulerRawDeferredEntry.pop V who s=Some out->Raw s out.
Proof.
 unfold SourceSchedulerRawDeferredEntry.pop,SourceSchedulerRoutedQueue.pop.
 destruct(SourceDeferredRefCalls.pop who(R.refs V(S.routing V s)))as[[after answer]|];try discriminate.
 intro Run;injection Run as Equal;subst out;split;[reflexivity|split;reflexivity].
Qed.
Theorem trans s mid out:Frame s mid->Frame mid out->Frame s out.
Proof. apply raw_trans. Qed.
End Payload.
End SourceSchedulerQueueActorPopFrames.
Print Assumptions SourceSchedulerQueueActorPopFrames.entry.
