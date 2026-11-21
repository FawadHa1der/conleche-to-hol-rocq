(** Actor-selected commands preserve all other callers' reference phases.
    The selected actor's inactive-reference frame is derived from the
    concrete command, making simultaneous reference availability an
    invariant of actual actor updates rather than an assumed frame. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerQueueActorCommands SourceSchedulerQueueActorState SourceSchedulerQueueActorRebase
 SourceSchedulerActorQuiet SourceSchedulerFramedEntry SourceSchedulerRawDeferredState SourceSchedulerRawDeferredFinish
 SourceSchedulerDeferredTailCaller SourceSchedulerDeferredCallerState SourceSchedulerCountReadCaller SourceSchedulerTreeModifyCaller
 SourceSchedulerCountModifyCaller SourceDeferredConcurrentRefs SourceSchedulerDeferredLock SourceTypedRefProtocol SourceTypedRefThreadFrames
 SourceTypedRefHistory SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorReferenceFrames.
Section Payload.
Context(V:Type)(who:nat).
Lemma tail_refs s program event out next:SourceSchedulerDeferredTailCaller.Step V who s program event out next->SourceSchedulerFramedEntry.refs V s out.
Proof.
 intro Run;destruct Run as[s next out Call|s next out Call].
 - unfold SourceSchedulerRawDeferredFinish.finish in Call;destruct(SourceSchedulerDeferredLock.finish who(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s)));[|discriminate].
   injection Call as Out;subst out;split;reflexivity.
 - destruct Call;split;reflexivity.
Qed.
Theorem own_frame hash base gate ds jobs s out:SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->SourceSchedulerActorQuiet.Frame V who s out.
Proof.
 intro Run;destruct Run as[s out Actual Same|s next raw At Call|s records next raw At Permit Call|s next raw At Permit Call|s op next raw At Permit Call|s next mutex At Call|s next mutex At Call|s program event out next Call|s kept records next out Idle Own Layout Entry|s next out Idle Own Entry].
 - split;intros _;unfold SourceSchedulerActorQuiet.treePhase,SourceSchedulerActorQuiet.countPhase;rewrite Same;reflexivity.
 - split;[intros _;reflexivity|intro Impossible;contradiction].
 - split;[intro Impossible;contradiction|intros _;reflexivity].
 - split;[intro Impossible;contradiction|intros _;reflexivity].
 - split;[intros _;reflexivity|intro Impossible;contradiction].
 - split;intros _;reflexivity.
 - split;intros _;reflexivity.
 - apply SourceSchedulerFramedEntry.frame;eapply tail_refs;exact Call.
 - apply SourceSchedulerFramedEntry.frame;exact(proj1(SourceSchedulerFramedEntry.enqueue_view V who s kept records out Entry)).
 - apply SourceSchedulerFramedEntry.frame;exact(proj1(SourceSchedulerFramedEntry.pop_view V who s out Entry)).
Qed.
Theorem own_quiet hash base gate ds jobs s out:SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->
 SourceSchedulerActorQuiet.Valid V who s->SourceSchedulerActorQuiet.Valid V who out.
Proof.
 intros Run Before;eapply SourceSchedulerActorQuiet.one;[exact(SourceSchedulerQueueActorCommands.projection V who hash base gate ds jobs s out Run)|exact(own_frame hash base gate ds jobs s out Run)|exact Before].
Qed.
Theorem other_phases hash base gate ds jobs s out observer:observer<>who->SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs s out->
 SourceSchedulerQueueActorRebase.Phases V observer(SourceSchedulerDeferredCallerState.shared V s)(SourceSchedulerDeferredCallerState.shared V out).
Proof.
 intros Different Run;destruct Run as[s out Actual Same|s next raw At Call|s records next raw At Permit Call|s next raw At Permit Call|s op next raw At Permit Call|s next mutex At Call|s next mutex At Call|s program event out next Call|s kept records next out Idle Own Layout Entry|s next out Idle Own Entry].
 - rewrite Same;split;reflexivity.
 - split;[reflexivity|change(SourceTypedRefProtocol.threads raw observer=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountReadCaller.shared V s)))observer)].
   exact(SourceTypedRefThreadFrames.invoke_other nat unit _ who _ raw Call observer Different).
 - split;[change(SourceTypedRefProtocol.threads raw observer=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))observer)|reflexivity].
   exact(SourceTypedRefThreadFrames.invoke_other SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call observer Different).
 - split;[change(SourceTypedRefProtocol.threads raw observer=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerTreeModifyCaller.shared V s)))observer)|reflexivity].
   exact(SourceTypedRefThreadFrames.invoke_other SourceTreeCore.Tree SourceDeferredRefCalls.Reply _ who _ raw Call observer Different).
 - split;[reflexivity|change(SourceTypedRefProtocol.threads raw observer=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(SourceSchedulerRawDeferredState.raw V(SourceSchedulerCountModifyCaller.shared V s)))observer)].
   exact(SourceTypedRefThreadFrames.invoke_other nat unit _ who _ raw Call observer Different).
 - split;reflexivity.
 - split;reflexivity.
 - apply SourceSchedulerQueueActorRebase.references;eapply tail_refs;exact Call.
 - apply SourceSchedulerQueueActorRebase.references;exact(proj1(SourceSchedulerFramedEntry.enqueue_view V who s kept records out Entry)).
 - apply SourceSchedulerQueueActorRebase.references;exact(proj1(SourceSchedulerFramedEntry.pop_view V who s out Entry)).
Qed.
Theorem selected hash base gate ds jobs state out:
 SourceSchedulerQueueActorCommands.Step V who hash base gate ds jobs(SourceSchedulerQueueActorState.caller V who state)out->
 SourceSchedulerQueueActorState.Quiet V state->SourceSchedulerQueueActorState.Quiet V(SourceSchedulerQueueActorState.select V who state out).
Proof.
 intros Run Before observer;destruct(Nat.eq_dec observer who)as[Same|Different].
 - subst observer;rewrite SourceSchedulerQueueActorState.selected;eapply own_quiet;[exact Run|exact(Before who)].
 - rewrite(SourceSchedulerQueueActorState.other V who state out observer Different).
   eapply SourceSchedulerQueueActorRebase.quiet;[|exact(Before observer)].
   pose proof(other_phases hash base gate ds jobs _ _ observer Different Run)as Frame.
   rewrite SourceSchedulerQueueActorState.shared_caller in Frame;rewrite SourceSchedulerQueueActorState.shared_caller;exact Frame.
Qed.
End Payload.
End SourceSchedulerQueueActorReferenceFrames.
Print Assumptions SourceSchedulerQueueActorReferenceFrames.selected.
