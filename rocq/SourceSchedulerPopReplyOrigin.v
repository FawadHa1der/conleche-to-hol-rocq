(** A delayed successful pop reply retains globally recorded readiness.
    Its origin is the actual callback release in the paired scheduler;
    intervening physical steps preserve that historical provenance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerTreePhysicalOrigin SourceSchedulerTreeModifyOrigin
 SourceSchedulerRawPopOrigin SourceSchedulerReadyMonotone SourceSchedulerDeferredActions
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredExecution SourceSchedulerRoutedState
 SourceSchedulerReadyRecords SourceDeferredConcurrentRefs SourceDeferredStageCallbacks
 SourceDeferredRefCalls SourceTreeCore SourceTypedRefHistory SourceTypedRefProtocol.
Unset Implicit Arguments.
Module SourceSchedulerPopReplyOrigin.
Section Payload.
Context(V:Type)(who:nat).
Theorem ready hash base gate ds jobs s raw out key:
 SourceSchedulerRawDeferredState.Valid V hash base gate ds jobs s->
 SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control(SourceSchedulerRawDeferredState.raw V s))=Some(who,SourceDeferredRefCalls.popTree)->
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V s raw)out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.Returned(inr(inr(Some key)))->
 In key(SourceSchedulerReadyRecords.ready(SourceSchedulerRoutedState.receipts V(SourceSchedulerRawDeferredState.routing V out))).
Proof.
 intros Valid Permit Call Run Reply.
 pose proof(SourceSchedulerDeferredActions.write_tree V hash base gate ds jobs s who SourceDeferredRefCalls.popTree raw Valid Permit Call)as Started.
 destruct(SourceSchedulerTreePhysicalOrigin.called V who SourceDeferredRefCalls.popTree hash base gate ds jobs s raw out(inr(Some key))Call Run Reply)
 as[before[after[event_raw[old[Prefix[Step[Tick[Observe[Result Suffix]]]]]]]]].
 pose proof(SourceSchedulerTreeModifyOrigin.preserved V who SourceDeferredRefCalls.popTree hash base gate ds jobs _ _ Prefix Started)as Before.
 pose proof(SourceSchedulerRawPopOrigin.ready V hash base gate ds jobs before who event_raw who old key(snd(SourceDeferredRefCalls.popTree old))Before Tick)as Origin.
 pose proof(SourceSchedulerRawDeferredExecution.more V hash base gate ds jobs before after out
  (proj1(SourceSchedulerTreeModifyOrigin.one V who SourceDeferredRefCalls.popTree hash base gate ds jobs before after Step))
  (SourceSchedulerTreePhysicalOrigin.physical V who SourceDeferredRefCalls.popTree hash base gate ds jobs after out Suffix))as Tail.
 exact(proj1(SourceSchedulerReadyMonotone.history V hash base gate ds jobs before out Tail)key Origin).
Qed.
End Payload.
End SourceSchedulerPopReplyOrigin.
Print Assumptions SourceSchedulerPopReplyOrigin.ready.
