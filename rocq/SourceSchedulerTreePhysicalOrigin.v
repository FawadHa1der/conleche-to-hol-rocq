(** A delayed tree reply has an actual paired-state origin, not only
    a projected reference-history witness. This retains the scheduler
    ownership invariant at the precise callback release. *)
From ConLeche Require Import SourceSchedulerTreeModifyOrigin SourceDeferredTreeReplyStep
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave SourceSchedulerRawDeferredExecution
 SourceDeferredConcurrentRefs SourceTypedRefProtocol SourceTypedRefAwait SourceTypedRefThreadFrames
 SourceTypedRefHistory SourceDeferredRefCalls SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerTreePhysicalOrigin.
Section Payload.
Context(V:Type)(who:nat)(callback:SourceTreeCore.Tree->SourceDeferredRefCalls.Reply*SourceTreeCore.Tree).
Definition ref s:=SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s).
Theorem produced hash base gate ds jobs s out answer:SourceSchedulerTreeModifyOrigin.Step V who hash base gate ds jobs s out->
 SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(SourceTypedRefProtocol.threads(ref s)who)->
 SourceTypedRefProtocol.threads(ref s)who<>SourceTypedRefProtocol.Returned(inr answer)->SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr answer)->exists raw old,
 SourceTypedRefProtocol.tick who(ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer(snd(callback old))) /\
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerRawDeferredState.raw V s)raw(SourceTypedRefProtocol.Modify who old answer(snd(callback old)))=Some(SourceSchedulerRawDeferredState.raw V out) /\ fst(callback old)=answer.
Proof.
 intro Run;destruct Run as[s out Actual Frame|s next Actual Frame];intros Fit Before Reply.
 - unfold ref in Reply;rewrite Frame in Reply;contradiction.
 - exact(SourceDeferredTreeReplyStep.produced callback who(SourceSchedulerRawDeferredState.raw V s)next answer Actual Fit Before Reply).
Qed.
Theorem origin hash base gate ds jobs s out answer:SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs s out->
 SourceTypedRefAwait.Fits SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(SourceTypedRefProtocol.threads(ref s)who)->
 SourceTypedRefProtocol.threads(ref s)who<>SourceTypedRefProtocol.Returned(inr answer)->SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr answer)->exists before after raw old,
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs s before /\ SourceSchedulerTreeModifyOrigin.Step V who hash base gate ds jobs before after /\
 SourceTypedRefProtocol.tick who(ref before)=Some(raw,SourceTypedRefProtocol.Modify who old answer(snd(callback old))) /\
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerRawDeferredState.raw V before)raw(SourceTypedRefProtocol.Modify who old answer(snd(callback old)))=Some(SourceSchedulerRawDeferredState.raw V after) /\ fst(callback old)=answer /\
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs after out.
Proof.
 intro Run;induction Run as[s|s mid out First Rest IH];intros Fit Before Reply;[contradiction|].
 pose proof(SourceTypedRefAwait.preserved SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who(ref s)(ref mid)
  (proj2(SourceSchedulerTreeModifyOrigin.one V who callback hash base gate ds jobs s mid First))Fit)as MidFit.
 assert(Cases:(exists result,SourceTypedRefProtocol.threads(ref mid)who=SourceTypedRefProtocol.Returned result)\/(forall result,SourceTypedRefProtocol.threads(ref mid)who<>SourceTypedRefProtocol.Returned result)).
 {destruct(SourceTypedRefProtocol.threads(ref mid)who);try(right;intros result Impossible;discriminate);left;eexists;reflexivity. }
 destruct Cases as[[result Middle]|NotReturned].
 - rewrite Middle in MidFit;destruct result as[read|result];[contradiction|].
   pose proof(SourceTypedRefAwait.returned_history SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)who(ref mid)(ref out)(inr result)
    (SourceSchedulerTreeModifyOrigin.projection V who callback hash base gate ds jobs mid out Rest)Middle)as Same.
   rewrite Reply in Same;injection Same as Equal;subst result.
   destruct(produced hash base gate ds jobs s mid answer First Fit Before Middle)as[raw[old[Tick[Observe Result]]]].
   exists s,mid,raw,old;split;[constructor|split;[exact First|split;[exact Tick|split;[exact Observe|split;assumption]]]].
 - destruct(IH MidFit(NotReturned(inr answer))Reply)as[before[after[raw[old[Prefix[Step[Tick[Observe[Result Suffix]]]]]]]]].
   exists before,after,raw,old;split;[eapply SourceSchedulerTreeModifyOrigin.more;[exact First|exact Prefix]|split;[exact Step|split;[exact Tick|split;[exact Observe|split;assumption]]]].
Qed.
Theorem called hash base gate ds jobs s raw out answer:
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet callback)(ref s)=Some raw->SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V s raw)out->
 SourceTypedRefProtocol.threads(ref out)who=SourceTypedRefProtocol.Returned(inr answer)->exists before after event_raw old,
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V s raw)before /\ SourceSchedulerTreeModifyOrigin.Step V who hash base gate ds jobs before after /\
 SourceTypedRefProtocol.tick who(ref before)=Some(event_raw,SourceTypedRefProtocol.Modify who old answer(snd(callback old))) /\
 SourceDeferredConcurrentRefs.observe_tree(SourceSchedulerRawDeferredState.raw V before)event_raw(SourceTypedRefProtocol.Modify who old answer(snd(callback old)))=Some(SourceSchedulerRawDeferredState.raw V after) /\ fst(callback old)=answer /\
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs after out.
Proof.
 intros Call Run Reply;eapply origin;[exact Run|exact(SourceTypedRefAwait.invoked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefAwait.Modify SourceTreeCore.Tree SourceDeferredRefCalls.Reply callback)(ref s)who raw Call)| |exact Reply].
 change(SourceTypedRefProtocol.threads raw who<>SourceTypedRefProtocol.Returned(inr answer));rewrite(SourceTypedRefThreadFrames.invoke_owner SourceTreeCore.Tree SourceDeferredRefCalls.Reply(ref s)who(SourceTypedRefHistory.ModifyGet callback)raw Call);discriminate.
Qed.
Theorem physical hash base gate ds jobs s out:SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs s out->SourceSchedulerRawDeferredExecution.Runs V hash base gate ds jobs s out.
Proof. intro Run;induction Run;[constructor|eapply SourceSchedulerRawDeferredExecution.more;[exact(proj1(SourceSchedulerTreeModifyOrigin.one V who callback hash base gate ds jobs _ _ H))|exact IHRun]]. Qed.
End Payload.
End SourceSchedulerTreePhysicalOrigin.
Print Assumptions SourceSchedulerTreePhysicalOrigin.called.
