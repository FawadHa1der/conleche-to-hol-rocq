(** A successfully invoked source count instruction has a finite complete
    execution despite overlapping count readers. The retained unit reply
    resumes exactly its original increment/decrement continuation. *)
From ConLeche Require Import SourceSchedulerCountCallerProgress SourceSchedulerCountModifyCaller
 SourceSchedulerTreeInstructionComplete SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs
 SourceDeferredStageCallbacks SourceTypedRefHistory SourceTypedRefThreadFrames SourceTypedRefProtocol
 SourceSchedulerDeferredCallerExecution SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps.
Unset Implicit Arguments.
Module SourceSchedulerCountInstructionComplete.
Section Payload.
Context(V:Type)(who:nat).
Theorem complete hash base gate ds jobs s op next raw:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceSchedulerCountModifyCaller.callback op)->
 SourceTypedRefHistory.invoke nat unit who(SourceTypedRefHistory.ModifyGet(SourceSchedulerCountModifyCaller.callback op))(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->exists out,
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs out /\
 SourceSchedulerDeferredCallerExecution.Runs V who hash base gate ds jobs(SourceSchedulerDeferredCallerState.Ready V s(SourceSchedulerCountModifyCaller.program op next))(SourceSchedulerDeferredCallerState.Ready V out next).
Proof.
 intros Valid Permit Call.
 pose proof(SourceSchedulerCountModifyCaller.call V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))op next raw eq_refl Permit Call)as Invoke.
 pose proof(SourceSchedulerCountModifyCaller.one V who hash base gate ds jobs(SourceSchedulerCountModifyCaller.mkState V s(SourceSchedulerCountModifyCaller.Running(SourceSchedulerCountModifyCaller.program op next)))_(conj Valid I)Invoke)as Started.
 pose proof(SourceTypedRefThreadFrames.invoke_owner nat unit _ who _ raw Call)as Waiting.
 destruct(SourceSchedulerCountCallerProgress.pending V who hash base gate ds jobs _ op Started Waiting)as[final[Trace[After[Reply At]]]].
 change(SourceSchedulerCountModifyCaller.control V final=SourceSchedulerCountModifyCaller.Pending op next)in At.
 exists(SourceSchedulerCountModifyCaller.shared V final);split;[exact(proj1 After)|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.count_start|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.count;exact Invoke|].
 eapply SourceSchedulerTreeInstructionComplete.append;[exact Trace|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.count;eapply SourceSchedulerCountModifyCaller.resume;[exact At|exact Reply]|].
 eapply SourceSchedulerDeferredCallerExecution.more;[apply SourceSchedulerDeferredCallerSteps.count_done;reflexivity|constructor].
Qed.
End Payload.
End SourceSchedulerCountInstructionComplete.
Print Assumptions SourceSchedulerCountInstructionComplete.complete.
