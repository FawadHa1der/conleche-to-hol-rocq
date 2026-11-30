(** The two source tree instructions retain their exact callback and
    continuation through dispatch, invocation and reply resumption. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerTreeModifyCaller SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps
 SourceSchedulerQueueActorCommands SourceDeferredCallerProgram SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs
 SourceDeferredStageCallbacks SourceTypedRefProtocol SourceTypedRefHistory SourceTreeCore SourceDeferredRefCalls SourceDeferredTreeValues.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTreeInstruction.
Inductive Operation:=Insert(records:list nat)|Remove.
Definition callback op:=match op with Insert records=>SourceSchedulerTreeModifyCaller.insert_callback records|Remove=>SourceDeferredRefCalls.popTree end.
Definition reply op value:SourceDeferredRefCalls.Reply:=match op with
 |Insert _=>inl tt|Remove=>inr(fst(SourceDeferredTreeValues.pop value))end.
Definition program op(next:SourceDeferredRefCalls.Reply->SourceDeferredCallerProgram.Program):=match op with
 |Insert records=>SourceDeferredCallerProgram.Insert records(next(inl tt))|Remove=>SourceDeferredCallerProgram.Remove(fun answer=>next(inr answer))end.
Definition pending op(next:SourceDeferredRefCalls.Reply->SourceDeferredCallerProgram.Program):=match op with
 |Insert records=>SourceSchedulerTreeModifyCaller.InsertPending records(next(inl tt))|Remove=>SourceSchedulerTreeModifyCaller.RemovePending(fun answer=>next(inr answer))end.
Theorem computed op value:reply op value=fst(callback op value).
Proof. destruct op;[reflexivity|unfold reply,callback,SourceDeferredRefCalls.popTree;destruct(SourceDeferredTreeValues.pop value);reflexivity]. Qed.
Section Payload.
Context(V:Type)(who:nat).
Theorem started hash base gate ds jobs shared op next:
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V shared(program op next))
 (SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.mkState V shared(SourceSchedulerTreeModifyCaller.Running(program op next)))).
Proof. destruct op;[apply SourceSchedulerDeferredCallerSteps.insert_start|apply SourceSchedulerDeferredCallerSteps.remove_start]. Qed.
Theorem called hash base gate ds jobs s op next raw:
 SourceSchedulerTreeModifyCaller.control V s=SourceSchedulerTreeModifyCaller.Running(program op next)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some(who,callback op)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet(callback op))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))=Some raw->
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.invoked V(SourceSchedulerTreeModifyCaller.shared V s)raw(pending op next))).
Proof. destruct op;intros At Permit Call;[eapply SourceSchedulerQueueActorCommands.insert|eapply SourceSchedulerQueueActorCommands.remove];eassumption. Qed.
Theorem resumed hash base gate ds jobs s op next value:
 SourceSchedulerTreeModifyCaller.control V s=pending op next->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))who=SourceTypedRefProtocol.Returned(inr(reply op value))->
 SourceSchedulerDeferredCallerSteps.Step V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Tree V s)(SourceSchedulerDeferredCallerState.Tree V(SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerTreeModifyCaller.shared V s)(SourceSchedulerTreeModifyCaller.Running(next(reply op value))))).
Proof.
 destruct op as[records|];intros At Reply;apply SourceSchedulerDeferredCallerSteps.tree;cbn[reply].
 - eapply SourceSchedulerTreeModifyCaller.insert_resume;[exact At|exact Reply].
 - eapply SourceSchedulerTreeModifyCaller.remove_resume with(next:=fun answer=>next(inr answer))(answer:=fst(SourceDeferredTreeValues.pop value));[exact At|exact Reply].
Qed.
End Payload.
End SourceSchedulerQueueActorTreeInstruction.
Print Assumptions SourceSchedulerQueueActorTreeInstruction.resumed.
