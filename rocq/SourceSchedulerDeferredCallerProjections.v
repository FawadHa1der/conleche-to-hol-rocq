(** Erasing primitive caller continuations preserves their actual
    paired scheduler execution. Invocation and raw steps remain physical;
    caller resumption contributes only a control stutter. *)
From ConLeche Require Import SourceSchedulerTreeModifyCaller SourceSchedulerCountModifyCaller SourceSchedulerDeferredLockCaller
 SourceSchedulerRawDeferredExecution SourceDeferredTreeAwait SourceDeferredCountModifyAwait SourceDeferredConcurrentExecution
 SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerDeferredCallerProjections.
Section Payload.
Context(V:Type)(who:nat).
Theorem tree hash base gate ds jobs s out:SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerTreeModifyCaller.shared V s)(SourceSchedulerTreeModifyCaller.shared V out).
Proof.
 intro Run;destruct Run as[s records next raw At Permit Call|s next raw At Permit Call|s next Actual Frame|s next Actual Frame|s records next At Reply|s next answer At Reply].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.write_tree;[exact Permit|exact Call]|reflexivity]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.write_tree;[exact Permit|exact Call]|reflexivity]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[exact Actual|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredTreeAwait.projection SourceDeferredRefCalls.popTree who _ _ Actual))|exact Frame]|constructor].
 - constructor.
 - constructor.
Qed.
Theorem count hash base gate ds jobs s out:SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerCountModifyCaller.shared V s)(SourceSchedulerCountModifyCaller.shared V out).
Proof.
 intro Run;destruct Run as[s op next raw At Permit Call|s next Actual Frame|s next Actual Frame|s op next At Reply].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.write_count;[exact Permit|exact Call]|reflexivity]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[exact Actual|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[exact(proj1(SourceDeferredCountModifyAwait.projection(SourceSchedulerCountModifyCaller.callback SourceSchedulerCountModifyCaller.Subtract)who _ _ Actual))|exact Frame]|constructor].
 - constructor.
Qed.
Theorem lock hash base gate ds jobs s out:SourceSchedulerDeferredLockCaller.Step V who hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs(SourceSchedulerDeferredLockCaller.shared V s)(SourceSchedulerDeferredLockCaller.shared V out).
Proof.
 intro Run;destruct Run as[s next mutex At Call|s next Actual Frame|s next mutex At Acquire].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.request;exact Call|reflexivity]|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[exact Actual|constructor].
 - eapply SourceSchedulerRawDeferredExecution.more;[apply SourceSchedulerRawDeferredExecution.body;split;[eapply SourceDeferredConcurrentExecution.acquire;exact Acquire|reflexivity]|constructor].
Qed.
End Payload.
End SourceSchedulerDeferredCallerProjections.
Print Assumptions SourceSchedulerDeferredCallerProjections.tree.
Print Assumptions SourceSchedulerDeferredCallerProjections.count.
