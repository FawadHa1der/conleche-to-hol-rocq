(** An actual tree modify release advances the locked source stage.
    Count readers can remain in flight throughout; no whole-reference
    quiescence or supplied callback/result equality is required. *)
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredStageCallbacks SourceDeferredCriticalStages
 SourceSchedulerDeferredLock SourceDeferredRefCalls SourceTreeCore SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceDeferredTreeRelease.
Lemma tree_none s: SourceDeferredStageCallbacks.tree(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))=None->SourceDeferredStageCallbacks.tree_permit s=None.
Proof. intro Empty;unfold SourceDeferredStageCallbacks.tree_permit;rewrite Empty;destruct(SourceSchedulerDeferredLock.active s);reflexivity. Qed.
Lemma count_none s: SourceDeferredStageCallbacks.count(SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue s))=None->SourceDeferredStageCallbacks.count_permit s=None.
Proof. intro Empty;unfold SourceDeferredStageCallbacks.count_permit;rewrite Empty;destruct(SourceSchedulerDeferredLock.active s);reflexivity. Qed.
Theorem modified s owner raw who old answer value:SourceDeferredConcurrentRefs.Valid s->
 SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->exists out,
 SourceDeferredConcurrentRefs.observe_tree s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out /\ SourceDeferredConcurrentRefs.Valid out.
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Tick.
 destruct(SourceTypedRefSingleWriter.ticked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.tree_ref s)raw
  (SourceTypedRefProtocol.Modify who old answer value)TreeSafe Tick)as[f[Permit[Effect Cleared]]].
 destruct(SourceTypedRefProtocol.refinement SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.tree_ref s)owner raw
  (SourceTypedRefProtocol.Modify who old answer value)Tree Tick)as[updated[[Old Updated]After]];subst old updated.
 destruct(SourceDeferredStageCallbacks.tree_owner(SourceDeferredConcurrentRefs.control s)who f Permit)as[Active Callback].
 destruct(SourceDeferredStageCallbacks.tree_step(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))f answer value Callback(eq_sym Effect))as[next[Stage[TreeValue[CountValue NoTree]]]].
 pose proof(SourceDeferredStageCallbacks.advance(SourceDeferredConcurrentRefs.control s)who next Active Stage)as Advance.
 pose proof(SourceSchedulerDeferredLock.advanced who(SourceDeferredConcurrentRefs.control s)(SourceSchedulerDeferredLock.mkState(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))next(SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)))Control Advance)as NextControl.
 assert(NoCount:SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s)=None)by(apply count_none;eapply SourceDeferredStageCallbacks.tree_exclusive;exact Callback).
 rewrite NoCount in CountSafe.
 exists(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.mkState(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))next(SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)))raw(SourceDeferredConcurrentRefs.count_ref s));split.
 - unfold SourceDeferredConcurrentRefs.observe_tree;rewrite Advance;reflexivity.
 - split;[exact NextControl|split;[cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref SourceSchedulerDeferredLock.queue];rewrite TreeValue;exact After|split]].
   + cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.count_ref SourceSchedulerDeferredLock.queue];rewrite CountValue;exact Count.
   + split.
     * cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref];rewrite tree_none;[exact Cleared|exact NoTree].
     * cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.count_ref];apply SourceTypedRefSingleWriter.no_writer;exact CountSafe.
Qed.
Theorem stutter s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->
 (forall who old answer value,event<>SourceTypedRefProtocol.Modify who old answer value)->
 (forall who old value,event<>SourceTypedRefProtocol.Swapped who old value)->exists out,
 SourceDeferredConcurrentRefs.observe_tree s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out.
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Tick NoModify NoSwap.
 pose proof(SourceTypedRefSingleWriter.ticked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.tree_ref s)raw event TreeSafe Tick)as Safe.
 destruct(SourceTypedRefProtocol.refinement SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.tree_ref s)owner raw event Tree Tick)as[value[Observed After]].
 destruct event as[|who read|who old answer next|who old next].
 - cbn[SourceTypedRefProtocol.Observe]in Observed;subst value.
   exists(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)raw(SourceDeferredConcurrentRefs.count_ref s));split;[reflexivity|split;[exact Control|split;[exact After|split;[exact Count|split;assumption]]]].
 - destruct Observed as[Read Equal];subst value.
   exists(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)raw(SourceDeferredConcurrentRefs.count_ref s));split;[reflexivity|split;[exact Control|split;[exact After|split;[exact Count|split;assumption]]]].
 - exfalso;exact(NoModify who old answer next eq_refl).
 - exfalso;exact(NoSwap who old next eq_refl).
Qed.
Theorem ticked s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.tree_ref s)=Some(raw,event)->exists out,
 SourceDeferredConcurrentRefs.observe_tree s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out /\ SourceDeferredConcurrentRefs.advance_tree owner s=Some(out,event).
Proof.
 intros Before Tick.
 assert(Next:exists out,SourceDeferredConcurrentRefs.observe_tree s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out).
 {destruct event as[|who read|who old answer next|who old next].
  - eapply stutter;[exact Before|exact Tick|intros;discriminate|intros;discriminate].
  - eapply stutter;[exact Before|exact Tick|intros;discriminate|intros;discriminate].
  - eapply modified;[exact Before|exact Tick].
  - pose proof(SourceTypedRefSingleWriter.ticked SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.tree_ref s)raw
     (SourceTypedRefProtocol.Swapped who old next)(proj1(proj2(proj2(proj2 Before))))Tick)as Impossible;contradiction. }
 destruct Next as[out[Observed Valid]];exists out;split;[exact Observed|split;[exact Valid|unfold SourceDeferredConcurrentRefs.advance_tree;rewrite Tick,Observed;reflexivity]].
Qed.
End SourceDeferredTreeRelease.
Print Assumptions SourceDeferredTreeRelease.ticked.
