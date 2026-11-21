(** Concrete raw calls and mutex operations at the paired scheduler
    interface. Every underlying reference tick lifts without an added
    guard; writer permissions identify the actual selected source stage. *)
From ConLeche Require Import SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceSchedulerRawDeferredExecution SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution
 SourceDeferredRawFrames SourceDeferredStageCallbacks SourceSchedulerDeferredLock SourceSchedulerMutex
 SourceTypedRefProtocol SourceTypedRefHistory SourceDeferredRefCalls SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerDeferredActions.
Section Payload.
Context(V:Type).
Lemma lifted hash base gate ds jobs s next:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredRawFrames.Body(SourceSchedulerRawDeferredState.raw V s)next->
 SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs s(SourceSchedulerRawDeferredInterleave.raw V s next) /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s next).
Proof. intros Before Body;split;[apply SourceSchedulerRawDeferredExecution.body;exact Body|eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;exact Body]]. Qed.
Theorem read hash base gate ds jobs s who raw:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceTypedRefHistory.invoke nat unit who SourceTypedRefHistory.Get(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))raw)).
Proof. intros Before Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.read;exact Call|reflexivity]]. Qed.
Theorem write_tree hash base gate ds jobs s who f raw:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,f)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))raw(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s)))).
Proof. intros Before Permit Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.write_tree;[exact Permit|exact Call]|reflexivity]]. Qed.
Theorem write_count hash base gate ds jobs s who f raw:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,f)->
 SourceTypedRefHistory.invoke nat unit who(SourceTypedRefHistory.ModifyGet f)(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))raw)).
Proof. intros Before Permit Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.write_count;[exact Permit|exact Call]|reflexivity]]. Qed.
Theorem tree_ticked hash base gate ds jobs s who raw event:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceTypedRefProtocol.tick who(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some(raw,event)->exists next,
 SourceDeferredConcurrentRefs.advance_tree who(SourceSchedulerRawDeferredState.raw V s)=Some(next,event) /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s next).
Proof.
 intros Before Tick;destruct(SourceDeferredRawFrames.tree_ticked(SourceSchedulerRawDeferredState.raw V s)who raw event(proj1(proj2 Before))Tick)as[next[Body Actual]].
 exists next;split;[exact Actual|exact(proj2(lifted hash base gate ds jobs s next Before Body))].
Qed.
Theorem count_ticked hash base gate ds jobs s who raw event:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceTypedRefProtocol.tick who(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some(raw,event)->exists next,
 SourceDeferredConcurrentRefs.advance_count who(SourceSchedulerRawDeferredState.raw V s)=Some(next,event) /\ SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(SourceSchedulerRawDeferredInterleave.raw V s next).
Proof.
 intros Before Tick;destruct(SourceDeferredRawFrames.count_ticked(SourceSchedulerRawDeferredState.raw V s)who raw event(proj1(proj2 Before))Tick)as[next[Body Actual]].
 exists next;split;[exact Actual|exact(proj2(lifted hash base gate ds jobs s next Before Body))].
Qed.
Definition sync(s:SourceSchedulerRawDeferredState.State V)mutex:=SourceSchedulerRawDeferredInterleave.raw V s(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.sync(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))mutex)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))).
Theorem requested hash base gate ds jobs s who mutex:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutex.begin who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(sync s mutex).
Proof. intros Before Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.request;exact Call|reflexivity]]. Qed.
Theorem acquired hash base gate ds jobs s who mutex:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutex.acquire who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(sync s mutex).
Proof. intros Before Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.acquire;exact Call|reflexivity]]. Qed.
Theorem notified hash base gate ds jobs s who mutex:SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceSchedulerMutex.wake who(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)))=Some mutex->SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(sync s mutex).
Proof. intros Before Call;eapply SourceSchedulerRawDeferredExecution.one;[exact Before|apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.notify;exact Call|reflexivity]]. Qed.
End Payload.
End SourceSchedulerDeferredActions.
Print Assumptions SourceSchedulerDeferredActions.tree_ticked.
Print Assumptions SourceSchedulerDeferredActions.acquired.
