(** Shared scheduler replies feed local release buffers directly.
    Worker nextReady replies are consumed by their caller; release replies
    are appended once. The destination is a projection of caller control,
    with no fresh-key premise on the transition. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerGlobalReady
 SourceSchedulerReadyPrefix SourceSchedulerReadyRecords SourceSchedulerReadyBuffers SourceSchedulerBufferQueue
 SourceDeferredRefCalls SourceDeferredTreeBatch SourceDeferredTreeValues SourceTreeCore SourceDependencyGraph.
Import ListNotations SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerRoutedState.
Section Payload.
Context(V:Type).
Record State:=mkState{scheduler:SourceSchedulerGlobalState.State V;events:list SourceSchedulerGlobalSteps.CountEvent;receipts:list SourceSchedulerGlobalSteps.Receipt;
 buffers:SourceSchedulerReadyBuffers.Buffers;queued:list nat;tree:Tree;refs:SourceDeferredRefCalls.State}.
Definition initial hash base gate ds jobs:=mkState(SourceSchedulerGlobalReady.initial V hash base gate ds jobs)[][]SourceSchedulerReadyBuffers.initial[]Leaf SourceDeferredRefCalls.initial.
Definition Valid hash base gate ds jobs s:=SourceSchedulerGlobalSteps.Runs V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)
 (SourceSchedulerGlobalReady.initial V hash base gate ds jobs)(events s)(receipts s)(scheduler s) /\
 SourceSchedulerBufferQueue.Valid(SourceSchedulerReadyRecords.ready(receipts s))(queued s)(buffers s)(tree s)(refs s).
Definition routed(destination:option nat)(receipt:option SourceSchedulerGlobalSteps.Receipt)(local:SourceSchedulerReadyBuffers.Buffers):=match destination,receipt with
 |Some owner,Some(key,(_,true))=>SourceSchedulerReadyBuffers.set local owner(local owner++[key])|_,_=>local end.
Definition advance s event receipt out destination:=mkState out(events s++SourceSchedulerGlobalSteps.emit _ event[])(receipts s++SourceSchedulerGlobalSteps.emit _ receipt[])
 (routed destination receipt(buffers s))(queued s)(tree s)(refs s).
Theorem initialized hash base gate ds jobs:Valid hash base gate ds jobs(initial hash base gate ds jobs).
Proof. split;[constructor|apply SourceSchedulerBufferQueue.initialized]. Qed.
Lemma extend_ready ready next queued buffers tree refs:SourceSchedulerBufferQueue.Valid ready queued buffers tree refs->NoDup next->incl ready next->
 SourceSchedulerBufferQueue.Valid next queued buffers tree refs.
Proof.
 intros[[Unique[QueueUnique[QueueIn[Each Owned]]]]Queue]Distinct Included;split;[|exact Queue].
 split;[exact Distinct|split;[exact QueueUnique|split;[intros key Member;apply Included;apply QueueIn;exact Member|split;[exact Each|]]]].
 intros owner key Member;destruct(Owned owner key Member)as[Ready[Fresh Sole]];split;[apply Included;exact Ready|split;assumption].
Qed.
Theorem advanced hash base gate ds jobs s event receipt out destination:Valid hash base gate ds jobs s->
 SourceSchedulerGlobalSteps.Step V(SourceDependencyGraph.run hash base gate ds jobs)(length ds)(scheduler s)event receipt out->
 Valid hash base gate ds jobs(advance s event receipt out destination).
Proof.
 intros[History Queue]One;pose proof(SourceSchedulerReadyPrefix.extend V hash base gate ds jobs(events s)(receipts s)(scheduler s)event receipt out History One)as Next.
 split;[exact Next|].
 cbn[advance receipts queued buffers tree refs];rewrite SourceSchedulerReadyPrefix.ready_append.
 destruct receipt as[[key[index flag]]|];[destruct flag|];cbn[SourceSchedulerGlobalSteps.emit SourceSchedulerReadyRecords.ready].
 - destruct destination as[owner|];cbn[routed].
   + apply SourceSchedulerBufferQueue.received;[exact Queue|eapply SourceSchedulerReadyPrefix.fresh;[exact History|exact One]].
   + eapply extend_ready;[exact Queue| |intros value Member;apply in_or_app;left;exact Member].
     pose proof(SourceSchedulerGlobalReady.unique V hash base gate ds jobs _ _ _ Next)as Unique;rewrite SourceSchedulerReadyPrefix.ready_append in Unique;exact Unique.
 - rewrite app_nil_r;destruct destination;exact Queue.
 - rewrite app_nil_r;destruct destination;exact Queue.
Qed.
Definition queue_update s queued local tree refs:=mkState(scheduler s)(events s)(receipts s)local queued tree refs.
Theorem queue_updated hash base gate ds jobs s ledger local value after:Valid hash base gate ds jobs s->
 SourceSchedulerBufferQueue.Valid(SourceSchedulerReadyRecords.ready(receipts s))ledger local value after->Valid hash base gate ds jobs(queue_update s ledger local value after).
Proof. intros[History _]Queue;split;assumption. Qed.
End Payload.
End SourceSchedulerRoutedState.
Print Assumptions SourceSchedulerRoutedState.advanced.
