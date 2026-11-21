(** Actual deferred-count writes advance their authorized source stage
    even with overlapping unlocked reads. Every actual read observes the
    current staged count, which may temporarily differ from tree size. *)
From ConLeche Require Import SourceDeferredConcurrentRefs SourceDeferredStageCallbacks SourceDeferredCriticalStages
 SourceSchedulerDeferredLock SourceDeferredTreeRelease SourceDeferredRefCalls SourceTreeCore SourceTypedRefProtocol SourceTypedRefSingleWriter.
Unset Implicit Arguments.
Module SourceDeferredCountRelease.
Theorem modified s owner raw who old answer value:SourceDeferredConcurrentRefs.Valid s->
 SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,SourceTypedRefProtocol.Modify who old answer value)->exists out,
 SourceDeferredConcurrentRefs.observe_count s raw(SourceTypedRefProtocol.Modify who old answer value)=Some out /\ SourceDeferredConcurrentRefs.Valid out.
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Tick.
 destruct(SourceTypedRefSingleWriter.ticked nat unit(SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.count_ref s)raw
  (SourceTypedRefProtocol.Modify who old answer value)CountSafe Tick)as[f[Permit[Effect Cleared]]].
 destruct(SourceTypedRefProtocol.refinement nat unit(SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.count_ref s)owner raw
  (SourceTypedRefProtocol.Modify who old answer value)Count Tick)as[updated[[Old Updated]After]];subst old updated.
 destruct(SourceDeferredStageCallbacks.count_owner(SourceDeferredConcurrentRefs.control s)who f Permit)as[Active Callback].
 destruct(SourceDeferredStageCallbacks.count_step(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))f answer value Callback(eq_sym Effect))as[next[Stage[TreeValue[CountValue[NoTree[NoCount Finished]]]]]].
 pose proof(SourceDeferredStageCallbacks.advance(SourceDeferredConcurrentRefs.control s)who next Active Stage)as Advance.
 pose proof(SourceSchedulerDeferredLock.advanced who(SourceDeferredConcurrentRefs.control s)(SourceSchedulerDeferredLock.mkState(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))next(SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)))Control Advance)as NextControl.
 assert(NoTreeBefore:SourceDeferredStageCallbacks.tree_permit(SourceDeferredConcurrentRefs.control s)=None)by(apply SourceDeferredTreeRelease.tree_none;eapply SourceDeferredStageCallbacks.count_exclusive;exact Callback).
 rewrite NoTreeBefore in TreeSafe.
 exists(SourceDeferredConcurrentRefs.mkState(SourceSchedulerDeferredLock.mkState(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control s))next(SourceSchedulerDeferredLock.active(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.tree_ref s)raw);split.
 - unfold SourceDeferredConcurrentRefs.observe_count;rewrite Advance;reflexivity.
 - split;[exact NextControl|split;[cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref SourceSchedulerDeferredLock.queue];rewrite TreeValue;exact Tree|split]].
   + cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.count_ref SourceSchedulerDeferredLock.queue];rewrite CountValue;exact After.
   + split.
     * cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.tree_ref];rewrite SourceDeferredTreeRelease.tree_none;[exact TreeSafe|exact NoTree].
     * cbn[SourceDeferredConcurrentRefs.control SourceDeferredConcurrentRefs.count_ref];rewrite SourceDeferredTreeRelease.count_none;[exact Cleared|exact NoCount].
Qed.
Theorem stutter s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->
 (forall who old answer value,event<>SourceTypedRefProtocol.Modify who old answer value)->
 (forall who old value,event<>SourceTypedRefProtocol.Swapped who old value)->exists out,
 SourceDeferredConcurrentRefs.observe_count s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out.
Proof.
 intros[Control[Tree[Count[TreeSafe CountSafe]]]]Tick NoModify NoSwap.
 pose proof(SourceTypedRefSingleWriter.ticked nat unit(SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.count_ref s)raw event CountSafe Tick)as Safe.
 destruct(SourceTypedRefProtocol.refinement nat unit(SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.count_ref s)owner raw event Count Tick)as[value[Observed After]].
 destruct event as[|who read|who old answer next|who old next].
 - cbn[SourceTypedRefProtocol.Observe]in Observed;subst value.
   exists(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw);split;[reflexivity|split;[exact Control|split;[exact Tree|split;[exact After|split;assumption]]]].
 - destruct Observed as[Read Equal];subst value.
   exists(SourceDeferredConcurrentRefs.mkState(SourceDeferredConcurrentRefs.control s)(SourceDeferredConcurrentRefs.tree_ref s)raw);split;[reflexivity|split;[exact Control|split;[exact Tree|split;[exact After|split;assumption]]]].
 - exfalso;exact(NoModify who old answer next eq_refl).
 - exfalso;exact(NoSwap who old next eq_refl).
Qed.
Theorem ticked s owner raw event:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,event)->exists out,
 SourceDeferredConcurrentRefs.observe_count s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out /\ SourceDeferredConcurrentRefs.advance_count owner s=Some(out,event).
Proof.
 intros Before Tick.
 assert(Next:exists out,SourceDeferredConcurrentRefs.observe_count s raw event=Some out /\ SourceDeferredConcurrentRefs.Valid out).
 {destruct event as[|who read|who old answer next|who old next].
  - eapply stutter;[exact Before|exact Tick|intros;discriminate|intros;discriminate].
  - eapply stutter;[exact Before|exact Tick|intros;discriminate|intros;discriminate].
  - eapply modified;[exact Before|exact Tick].
  - pose proof(SourceTypedRefSingleWriter.ticked nat unit(SourceDeferredStageCallbacks.count_permit(SourceDeferredConcurrentRefs.control s))owner(SourceDeferredConcurrentRefs.count_ref s)raw
     (SourceTypedRefProtocol.Swapped who old next)(proj2(proj2(proj2(proj2 Before))))Tick)as Impossible;contradiction. }
 destruct Next as[out[Observed Valid]];exists out;split;[exact Observed|split;[exact Valid|unfold SourceDeferredConcurrentRefs.advance_count;rewrite Tick,Observed;reflexivity]].
Qed.
Theorem read_value s owner raw who value:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,SourceTypedRefProtocol.Read who value)->
 value=SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)).
Proof.
 intros Before Tick;destruct(SourceTypedRefProtocol.refinement nat unit(SourceDeferredCriticalStages.count(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))(SourceDeferredConcurrentRefs.count_ref s)owner raw(SourceTypedRefProtocol.Read who value)
  (proj1(proj2(proj2 Before)))Tick)as[next[[Value Same]Good]];exact Value.
Qed.
Theorem read_enqueue_gap s owner raw who value amount:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,SourceTypedRefProtocol.Read who value)->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.EnqueueCount amount->value+amount=SourceTreeCore.size(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))).
Proof.
 intros Before Tick Phase;rewrite(read_value s owner raw who value Before Tick).
 eapply SourceSchedulerDeferredLock.observed_enqueue_gap;[exact(proj1 Before)|exact Phase].
Qed.
Theorem read_pop_gap s owner raw who value key:SourceDeferredConcurrentRefs.Valid s->SourceTypedRefProtocol.tick owner(SourceDeferredConcurrentRefs.count_ref s)=Some(raw,SourceTypedRefProtocol.Read who value)->
 SourceDeferredCriticalStages.phase(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s))=SourceDeferredCriticalStages.PopCount key->value=S(SourceTreeCore.size(SourceDeferredCriticalStages.tree(SourceSchedulerDeferredLock.queue(SourceDeferredConcurrentRefs.control s)))).
Proof.
 intros Before Tick Phase;rewrite(read_value s owner raw who value Before Tick).
 eapply SourceSchedulerDeferredLock.observed_pop_gap;[exact(proj1 Before)|exact Phase].
Qed.
End SourceDeferredCountRelease.
Print Assumptions SourceDeferredCountRelease.ticked.
Print Assumptions SourceDeferredCountRelease.read_value.
