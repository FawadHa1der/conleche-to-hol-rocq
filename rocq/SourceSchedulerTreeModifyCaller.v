(** Source tree calls retain their typed caller continuations across
    raw execution and delayed resumption. Insert and remove callbacks are
    fixed by the literal source program; pending replies cannot be replaced
    by another caller. Transaction entry is supplied by the lock/entry layer. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceTypedRefAwait SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredTreeAwait SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredStageCallbacks
 SourceSchedulerDeferredLock SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave
 SourceSchedulerRawDeferredExecution SourceSchedulerDeferredActions SourceDeferredTreeBatch SourceDeferredRefCalls SourceTreeCore.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerTreeModifyCaller.
Definition insert_callback records(t:SourceTreeCore.Tree):SourceDeferredRefCalls.Reply*SourceTreeCore.Tree:=(inl tt,SourceDeferredTreeBatch.run records t).
Inductive Control:=Running(program:SourceDeferredCallerProgram.Program)|InsertPending(records:list nat)(next:SourceDeferredCallerProgram.Program)|RemovePending(next:option nat->SourceDeferredCallerProgram.Program).
Section Payload.
Context(V:Type)(who:nat).
Record State:=mkState{shared:SourceSchedulerRawDeferredState.State V;control:Control}.
Definition Valid hash base gate ds jobs s:=SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs(shared s) /\ match control s with
 |Running _=>True
 |InsertPending records _=>SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply(insert_callback records))(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who)
 |RemovePending _=>SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply SourceDeferredRefCalls.popTree)(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who)end.
Definition invoked shared raw local:=mkState(SourceSchedulerRawDeferredInterleave.raw V shared(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V shared))raw(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V shared))))local.
Inductive Step hash base gate ds jobs:State->State->Prop:=
 |insert_call:forall s records next raw,control s=Running(SourceDeferredCallerProgram.Insert records next)->
   SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))=Some(who,insert_callback records)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet(insert_callback records))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))=Some raw->
   Step hash base gate ds jobs s(invoked(shared s)raw(InsertPending records next))
 |remove_call:forall s next raw,control s=Running(SourceDeferredCallerProgram.Remove next)->SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))=Some(who,SourceDeferredRefCalls.popTree)->
   SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))=Some raw->
   Step hash base gate ds jobs s(invoked(shared s)raw(RemovePending next))
 |frame:forall s next,SourceSchedulerRawDeferredExecution.Step V hash base gate ds jobs(shared s)next->SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V next)=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s))->
   Step hash base gate ds jobs s(mkState next(control s))
 |raw:forall s next,SourceDeferredTreeAwait.Step who(SourceSchedulerRawDeferredState.raw V(shared s))next->SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control next)=SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(shared s)))->
   Step hash base gate ds jobs s(mkState(SourceSchedulerRawDeferredInterleave.raw V(shared s)next)(control s))
 |insert_resume:forall s records next,control s=InsertPending records next->SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned(inr(inl tt))->
   Step hash base gate ds jobs s(mkState(shared s)(Running next))
 |remove_resume:forall s next answer,control s=RemovePending next->SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(shared s)))who=SourceTypedRefProtocol.Returned(inr(inr answer))->
   Step hash base gate ds jobs s(mkState(shared s)(Running(next answer))).
Theorem one hash base gate ds jobs s out:Valid hash base gate ds jobs s->Step hash base gate ds jobs s out->Valid hash base gate ds jobs out.
Proof.
 intros[Shared Local]Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply].
 - split;[eapply SourceSchedulerDeferredActions.write_tree;[exact Shared|exact Permit|exact Call]|].
   exact(SourceTypedRefAwait.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply(insert_callback records))_ who raw Call).
 - split;[eapply SourceSchedulerDeferredActions.write_tree;[exact Shared|exact Permit|exact Call]|].
   exact(SourceTypedRefAwait.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply SourceDeferredRefCalls.popTree)_ who raw Call).
 - split;[eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|exact Actual]|].
   cbn[control shared];destruct(control s);[exact I|rewrite Frame;exact Local|rewrite Frame;exact Local].
 - split.
   + eapply SourceSchedulerRawDeferredExecution.one;[exact Shared|apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredTreeAwait.projection SourceDeferredRefCalls.popTree who _ _ Actual))|exact Frame]].
   + cbn[control shared SourceSchedulerRawDeferredInterleave.raw SourceSchedulerRawDeferredState.raw];destruct(control s);[exact I|eapply SourceDeferredTreeAwait.fit;[exact Actual|exact Local]|eapply SourceDeferredTreeAwait.fit;[exact Actual|exact Local]].
 - split;[exact Shared|exact I].
 - split;[exact Shared|exact I].
Qed.
Definition view s:=match control s with Running program=>program|InsertPending records next=>SourceDeferredCallerProgram.Insert records next|RemovePending next=>SourceDeferredCallerProgram.Remove next end.
Theorem control_one hash base gate ds jobs s out:Step hash base gate ds jobs s out->exists events,SourceDeferredCallerProgram.Runs(view s)events(view out).
Proof.
 intro Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply].
 - exists[];unfold view;rewrite At;constructor.
 - exists[];unfold view;rewrite At;constructor.
 - exists[];constructor.
 - exists[];constructor.
 - exists[SourceDeferredCallerProgram.Inserted records];unfold view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
 - exists[SourceDeferredCallerProgram.Removed answer];unfold view;rewrite At;eapply SourceDeferredCallerProgram.more;[constructor|constructor].
Qed.
End Payload.
End SourceSchedulerTreeModifyCaller.
Print Assumptions SourceSchedulerTreeModifyCaller.one.
Print Assumptions SourceSchedulerTreeModifyCaller.control_one.
