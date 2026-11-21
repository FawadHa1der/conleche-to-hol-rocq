(** Delayed tree-call replies have exactly the source callback's shape.
    This derives the insert/remove resumption cases from the invocation
    and physical wait history, rather than assuming a reply variant. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerTreeModifyOrigin SourceSchedulerTreeModifyCaller
 SourceSchedulerRawDeferredState SourceDeferredConcurrentRefs SourceTypedRefProtocol SourceTypedRefHistory
 SourceDeferredRefCalls SourceDeferredTreeValues SourceTreeCore.
Unset Implicit Arguments.
Module SourceSchedulerTreeCallReplies.
Section Payload.
Context(V:Type)(who:nat).
Theorem inserted hash base gate ds jobs s raw out records answer:
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who
 (SourceTypedRefHistory.ModifyGet(SourceSchedulerTreeModifyCaller.insert_callback records))
 (SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V s raw)out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.Returned(inr answer)->answer=inl tt.
Proof.
 intros Call Run Reply;destruct(SourceSchedulerTreeModifyOrigin.modify_origin V who(SourceSchedulerTreeModifyCaller.insert_callback records)hash base gate ds jobs s raw out answer Call Run Reply)
 as[before[after[old[Prefix[Tick[Value Suffix]]]]]];symmetry;exact Value.
Qed.
Theorem removed hash base gate ds jobs s raw out answer:
 SourceTypedRefHistory.invoke SourceTreeCore.Tree SourceDeferredRefCalls.Reply who(SourceTypedRefHistory.ModifyGet SourceDeferredRefCalls.popTree)
 (SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V s))=Some raw->
 SourceSchedulerTreeModifyOrigin.Runs V who hash base gate ds jobs(SourceSchedulerTreeModifyOrigin.called V s raw)out->
 SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(SourceSchedulerRawDeferredState.raw V out))who=SourceTypedRefProtocol.Returned(inr answer)->exists old,
 answer=inr(fst(SourceDeferredTreeValues.pop old)).
Proof.
 intros Call Run Reply;destruct(SourceSchedulerTreeModifyOrigin.modify_origin V who SourceDeferredRefCalls.popTree hash base gate ds jobs s raw out answer Call Run Reply)
 as[before[after[old[Prefix[Tick[Value Suffix]]]]]];exists old;symmetry;exact Value.
Qed.
End Payload.
End SourceSchedulerTreeCallReplies.
Print Assumptions SourceSchedulerTreeCallReplies.inserted.
Print Assumptions SourceSchedulerTreeCallReplies.removed.
