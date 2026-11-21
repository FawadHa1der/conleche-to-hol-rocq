(** The literal insert/remove instructions have finite executions through
    dispatch, actual invocation, both physical ticks and source resumption.
    The returned pop value is computed from the actual starting tree. *)
From ConLeche Require Import SourceSchedulerTreeCallerProgress SourceSchedulerTreeModifyCaller
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly
 SourceTypedRefModifyOnly SourceTypedRefThreadFrames SourceTypedRefHistory SourceTypedRefProtocol
 SourceDeferredStageCallbacks SourceDeferredRefCalls SourceDeferredTreeValues SourceTreeCore
 SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceSchedulerDeferredCallerExecution
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerTreeInstructionComplete.
Section Payload.
Context(V:Type)(who:nat).
Definition selected(s:SourceSchedulerRawDeferredState.State V):=fst(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))).
Lemma append hash base gate ds jobs s mid out:
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs s mid->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs mid out->
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs s out.
Proof. intro Run;induction Run;intro Tail;[exact Tail|eapply SourceSchedulerDeferredCallerExecution.more;[exact H|apply IHRun;exact Tail]]. Qed.
Theorem insert hash base gate ds jobs s records next raw:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Only Permit Call.
 pose proof(SourceSchedulerTreeModifyCaller.insert_call V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next)))records next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerTreeModifyCaller.one V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefModifyOnly.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Only Call)as StartedOnly.
 pose proof(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call)as Waiting.
 destruct(SourceSchedulerTreeCallerProgress.two V who hash base gate ds jobs _ _ Started StartedOnly Waiting)
 as[mid[final[First[Second[After[Reply At]]]]]].
 change(SourceSchedulerTreeModifyCaller.control V final=SourceSchedulerTreeModifyCaller.InsertPending records next)in At.
 change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V final)))who=SourceTypedRefProtocol.Returned(inr(inl tt)))in Reply.
 exists(SourceSchedulerTreeModifyCaller.shared V final);split;[exact(proj1 After)|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.insert_start|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Invoke|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact First|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Second|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.insert_resume;[exact At|exact Reply]|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree_done;reflexivity|constructor].
Qed.
Theorem remove hash base gate ds jobs s next raw:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceDeferredRefCalls.popTree)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(next(selected s))).
Proof.
 intros Valid Only Permit Call.
 pose proof(SourceSchedulerTreeModifyCaller.remove_call V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next)))next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerTreeModifyCaller.one V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefModifyOnly.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Only Call)as StartedOnly.
 pose proof(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call)as Waiting.
 destruct(SourceSchedulerTreeCallerProgress.two V who hash base gate ds jobs _ _ Started StartedOnly Waiting)
 as[mid[final[First[Second[After[Reply At]]]]]].
 change(SourceSchedulerTreeModifyCaller.control V final=SourceSchedulerTreeModifyCaller.RemovePending next)in At.
 change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V final)))who=SourceTypedRefProtocol.Returned(inr(inr(selected s))))in Reply.
 exists(SourceSchedulerTreeModifyCaller.shared V final);split;[exact(proj1 After)|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.remove_start|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Invoke|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact First|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Second|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.remove_resume;[exact At|exact Reply]|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.tree_done;reflexivity|constructor].
Qed.
End Payload.
End SourceSchedulerTreeInstructionComplete.
Print Assumptions SourceSchedulerTreeInstructionComplete.insert.
Print Assumptions SourceSchedulerTreeInstructionComplete.remove.
