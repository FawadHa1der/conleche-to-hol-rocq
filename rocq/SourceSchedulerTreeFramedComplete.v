(** Source tree instructions derive invocation availability from their
    caller position, preserve both inactive-reference obligations, and
    advance the exact critical section once before resuming. *)
From ConLeche Require Import SourceSchedulerTreeFramedProgress SourceSchedulerActorQuiet SourceSchedulerTreeModifyCaller
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceDeferredTreeModifyOnly
 SourceTypedRefModifyOnly SourceTypedRefThreadFrames SourceTypedRefHistory SourceTypedRefProtocol
 SourceDeferredStageCallbacks SourceDeferredRefCalls SourceDeferredTreeValues SourceTreeCore
 SourceSchedulerDeferredLock SourceDeferredCriticalStages SourceSchedulerDeferredCallerExecution
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceSchedulerTreeFramedComplete.
Section Payload.
Context(V:Type)(who:nat).
Definition selected(s:SourceSchedulerRawDeferredState.State V):=fst(SourceDeferredTreeValues.pop(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))))).
Theorem insert hash base gate ds jobs s records next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerTreeModifyCaller.insert_callback records)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(next)) /\
 SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Only Permit Quiet.
 destruct(SourceSchedulerActorQuiet.tree_available V who s(SourceDeferredCallerProgram.Insert records next)(SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))Quiet)as[raw Call].
 pose proof(SourceSchedulerTreeModifyCaller.insert_call V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next)))records next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerTreeModifyCaller.one V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Insert records next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefModifyOnly.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Only Call)as StartedOnly.
 pose proof(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call)as Waiting.
 destruct(SourceSchedulerTreeFramedProgress.two V who hash base gate ds jobs _ _ Started StartedOnly Waiting)
 as[mid[final[First[Frame1[Second[Frame2[After[Reply[At Advance]]]]]]]]].
 change(SourceSchedulerTreeModifyCaller.control V final=SourceSchedulerTreeModifyCaller.InsertPending records next)in At.
 change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V final)))who=SourceTypedRefProtocol.Returned(inr(inl tt)))in Reply.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Insert records next))(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerTreeModifyCaller.shared V final)(next))).
 {
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.insert_start|split;intros _;reflexivity|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Invoke|split;[intro Impossible;contradiction|intros _;reflexivity]|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact First|exact Frame1|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Second|exact Frame2|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.insert_resume;[exact At|exact Reply]|split;[intro Impossible;contradiction|intros _;reflexivity]|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree_done;reflexivity|split;[intro Impossible;contradiction|intros _;reflexivity]|constructor]. }
 exists(SourceSchedulerTreeModifyCaller.shared V final);split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Advance|exact Run]]].
Qed.
Theorem remove hash base gate ds jobs s next:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->SourceDeferredTreeModifyOnly.Only(SourceSchedulerRawDeferredState.raw V s)->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceDeferredRefCalls.popTree)->
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerActorQuiet.Valid V who(SourceSchedulerDeferredCallerState.Ready V out(next(selected s))) /\
 SourceSchedulerDeferredLock.advance who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V out)) /\
 SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V out(next(selected s))).
Proof.
 intros Valid Only Permit Quiet.
 destruct(SourceSchedulerActorQuiet.tree_available V who s(SourceDeferredCallerProgram.Remove next)(SourceTypedRefHistory.ModifyGet(SourceDeferredRefCalls.popTree))Quiet)as[raw Call].
 pose proof(SourceSchedulerTreeModifyCaller.remove_call V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next)))next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerTreeModifyCaller.one V who hash base gate ds jobs(SourceSchedulerTreeModifyCaller.mkState V s(SourceSchedulerTreeModifyCaller.Running(SourceDeferredCallerProgram.Remove next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefModifyOnly.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Only Call)as StartedOnly.
 pose proof(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call)as Waiting.
 destruct(SourceSchedulerTreeFramedProgress.two V who hash base gate ds jobs _ _ Started StartedOnly Waiting)
 as[mid[final[First[Frame1[Second[Frame2[After[Reply[At Advance]]]]]]]]].
 change(SourceSchedulerTreeModifyCaller.control V final=SourceSchedulerTreeModifyCaller.RemovePending next)in At.
 change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V final)))who=SourceTypedRefProtocol.Returned(inr(inr(selected s))))in Reply.
 assert(Run:SourceSchedulerActorQuiet.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceDeferredCallerProgram.Remove next))(SourceSchedulerDeferredCallerState.Ready V(SourceSchedulerTreeModifyCaller.shared V final)(next(selected s)))).
 {
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.remove_start|split;intros _;reflexivity|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Invoke|split;[intro Impossible;contradiction|intros _;reflexivity]|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact First|exact Frame1|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;exact Second|exact Frame2|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree;eapply SourceSchedulerTreeModifyCaller.remove_resume;[exact At|exact Reply]|split;[intro Impossible;contradiction|intros _;reflexivity]|].
 eapply SourceSchedulerActorQuiet.more;[apply SourceSchedulerDeferredCallerSteps.tree_done;reflexivity|split;[intro Impossible;contradiction|intros _;reflexivity]|constructor]. }
 exists(SourceSchedulerTreeModifyCaller.shared V final);split;[exact(proj1 After)|split;[eapply SourceSchedulerActorQuiet.history;[exact Run|exact Quiet]|split;[exact Advance|exact Run]]].
Qed.
End Payload.
End SourceSchedulerTreeFramedComplete.
Print Assumptions SourceSchedulerTreeFramedComplete.insert.
Print Assumptions SourceSchedulerTreeFramedComplete.remove.
