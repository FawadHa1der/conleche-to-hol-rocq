(** Deferred reference states retain arbitrary in-flight readers.
    Their good values are the mutex-controlled queue stage, and pending
    modify callbacks are exactly those authorized by that stage. *)
From ConLeche Require Import SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceDeferredStageCallbacks
 SourceDeferredRefCalls SourceTreeCore SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceDeferredConcurrentRefs.
Record State:=mkState{control:SourceSchedulerDeferredLock.State;tree_ref:SourceTypedRefProtocol.State SourceTreeCore.Tree SourceDeferredRefCalls.Reply;count_ref:SourceTypedRefProtocol.State nat unit}.
Definition initial:=mkState SourceSchedulerDeferredLock.initial(SourceTypedRefProtocol.initial SourceTreeCore.Leaf)(SourceTypedRefProtocol.initial 0).
Definition Valid s:=SourceSchedulerDeferredLock.Valid(control s) /\ SourceTypedRefProtocol.Good(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(control s)))(tree_ref s) /\
 SourceTypedRefProtocol.Good(SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(control s)))(count_ref s) /\
 SourceTypedRefSingleWriter.Safe SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredStageCallbacks.tree_permit(control s))(tree_ref s) /\
 SourceTypedRefSingleWriter.Safe nat unit(SourceDeferredStageCallbacks.count_permit(control s))(count_ref s).
Definition read owner s:=match SourceTypedRefHistory.invoke nat unit owner SourceTypedRefHistory.Get(count_ref s)with
 |None=>None|Some next=>Some(mkState(control s)(tree_ref s)next)end.
Definition write_tree owner f s:=match SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply owner(SourceTypedRefHistory.ModifyGet f)(tree_ref s)with
 |None=>None|Some next=>Some(mkState(control s)next(count_ref s))end.
Definition write_count owner f s:=match SourceTypedRefHistory.invoke nat unit owner(SourceTypedRefHistory.ModifyGet f)(count_ref s)with
 |None=>None|Some next=>Some(mkState(control s)(tree_ref s)next)end.
Definition observe_tree s raw(event:SourceTypedRefProtocol.Event SourceTreeCore.Tree SourceDeferredRefCalls.Reply):=match event with
 |SourceTypedRefProtocol.Modify who _ _ _=>match SourceSchedulerDeferredLock.advance who(control s)with
   |None=>None|Some next=>Some(mkState next raw(count_ref s))end
 |_=>Some(mkState(control s)raw(count_ref s))end.
Definition observe_count s raw(event:SourceTypedRefProtocol.Event nat unit):=match event with
 |SourceTypedRefProtocol.Modify who _ _ _=>match SourceSchedulerDeferredLock.advance who(control s)with
   |None=>None|Some next=>Some(mkState next(tree_ref s)raw)end
 |_=>Some(mkState(control s)(tree_ref s)raw)end.
Definition advance_tree owner s:=match SourceTypedRefProtocol.tick owner(tree_ref s)with
 |None=>None|Some(raw,event)=>match observe_tree s raw event with None=>None|Some next=>Some(next,event)end end.
Definition advance_count owner s:=match SourceTypedRefProtocol.tick owner(count_ref s)with
 |None=>None|Some(raw,event)=>match observe_count s raw event with None=>None|Some next=>Some(next,event)end end.
Theorem initialized:Valid initial.
Proof.
 split;[apply SourceSchedulerDeferredLock.initialized|split;[apply SourceTypedRefProtocol.initial_good|split;[apply SourceTypedRefProtocol.initial_good|split;apply SourceTypedRefSingleWriter.initialized]]].
Qed.
Theorem read_called owner s raw:Valid s->SourceTypedRefHistory.invoke nat unit owner SourceTypedRefHistory.Get(count_ref s)=Some raw->
 read owner s=Some(mkState(control s)(tree_ref s)raw) /\ Valid(mkState(control s)(tree_ref s)raw).
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Call;split;[unfold read;rewrite Call;reflexivity|].
 split;[exact Control|split;[exact Tree|split]].
 - eapply SourceTypedRefHistory.invoke_valid;[exact Count|exact Call].
 - split;[exact TreeSafe|eapply SourceTypedRefSingleWriter.invoked with(op:=SourceTypedRefHistory.Get)(who:=owner);[exact CountSafe|exact I|exact Call]].
Qed.
Theorem tree_called owner f s raw:Valid s->SourceDeferredStageCallbacks.tree_permit(control s)=Some(owner,f)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply owner(SourceTypedRefHistory.ModifyGet f)(tree_ref s)=Some raw->
 write_tree owner f s=Some(mkState(control s)raw(count_ref s)) /\ Valid(mkState(control s)raw(count_ref s)).
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Permit Call;split;[unfold write_tree;rewrite Call;reflexivity|].
 split;[exact Control|split;[eapply SourceTypedRefHistory.invoke_valid;[exact Tree|exact Call]|split;[exact Count|split]]].
 - eapply SourceTypedRefSingleWriter.invoked with(op:=SourceTypedRefHistory.ModifyGet f)(who:=owner);[exact TreeSafe|exact Permit|exact Call].
 - exact CountSafe.
Qed.
Theorem count_called owner f s raw:Valid s->SourceDeferredStageCallbacks.count_permit(control s)=Some(owner,f)->
 SourceTypedRefHistory.invoke nat unit owner(SourceTypedRefHistory.ModifyGet f)(count_ref s)=Some raw->
 write_count owner f s=Some(mkState(control s)(tree_ref s)raw) /\ Valid(mkState(control s)(tree_ref s)raw).
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Permit Call;split;[unfold write_count;rewrite Call;reflexivity|].
 split;[exact Control|split;[exact Tree|split;[eapply SourceTypedRefHistory.invoke_valid;[exact Count|exact Call]|split]]].
 - exact TreeSafe.
 - eapply SourceTypedRefSingleWriter.invoked with(op:=SourceTypedRefHistory.ModifyGet f)(who:=owner);[exact CountSafe|exact Permit|exact Call].
Qed.
End SourceDeferredConcurrentRefs.
Print Assumptions SourceDeferredConcurrentRefs.read_called.
Print Assumptions SourceDeferredConcurrentRefs.tree_called.
