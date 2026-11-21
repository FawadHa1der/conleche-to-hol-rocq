(** Every physical reference tick preserves a simultaneous caller. A
    pending caller uses its actual protected wait; an inactive caller's
    quiet phase makes a self-tick impossible and other ticks preserve it. *)
From ConLeche Require Import SourceSchedulerQueueActorState SourceSchedulerQueueActorRebase SourceSchedulerActorQuiet
 SourceSchedulerDeferredCallerState SourceSchedulerDeferredCallerSteps SourceSchedulerDeferredCallerPreservation
 SourceSchedulerCountReadCaller SourceSchedulerCountModifyCaller SourceSchedulerTreeModifyCaller
 SourceSchedulerRawDeferredState SourceSchedulerRawDeferredInterleave SourceSchedulerDeferredActions
 SourceDeferredConcurrentRefs SourceDeferredConcurrentExecution SourceDeferredRawFrames SourceDeferredMutexProjection
 SourceDeferredCountAwait SourceDeferredCountModifyAwait SourceDeferredTreeAwait SourceSchedulerMutex SourceSchedulerDeferredLock
 SourceTypedRefProtocol SourceTypedRefQuiet SourceTypedRefQuietTicks SourceTreeCore SourceDeferredRefCalls.
Unset Implicit Arguments.
Module SourceSchedulerQueueActorTickFrames.
Section Payload.
Context(V:Type)(who:nat).
Definition raw(s:SourceSchedulerDeferredCallerState.State V):=SourceSchedulerRawDeferredState.raw V(SourceSchedulerDeferredCallerState.shared V s).
Definition target s next:=SourceSchedulerQueueActorState.rebase V s(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerDeferredCallerState.shared V s)next).
Lemma outside_count s:SourceSchedulerActorQuiet.OutsideCount V s->SourceSchedulerActorQuiet.Valid V who s->
 SourceTypedRefQuiet.Quiet nat unit(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(raw s))who).
Proof. destruct s;intros Outside[Tree Count];try contradiction;exact Count. Qed.
Lemma outside_tree s:SourceSchedulerActorQuiet.OutsideTree V s->SourceSchedulerActorQuiet.Valid V who s->
 SourceTypedRefQuiet.Quiet SourceTreeCore.Tree SourceDeferredRefCalls.Reply(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(raw s))who).
Proof. destruct s;intros Outside[Tree Count];try contradiction;exact Tree. Qed.
Theorem inactive_count hash base gate ds jobs s caller ref event next:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerActorQuiet.Valid V who s->SourceSchedulerActorQuiet.OutsideCount V s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_count(raw s)ref event=Some next->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(target s next) /\ SourceSchedulerActorQuiet.Valid V who(target s next).
Proof.
 intros Valid Quiet Outside Tick Observe.
 pose proof(SourceSchedulerQueueActorState.caller_shared_valid V who hash base gate ds jobs s Valid)as Shared.
 assert(Body:SourceDeferredRawFrames.Body(raw s)next).
 { split;[eapply SourceDeferredConcurrentExecution.count_tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.count_observed;exact Observe]. }
 pose proof(proj2(SourceSchedulerDeferredActions.lifted V hash base gate ds jobs _ next Shared Body))as After.
 assert(Phases:SourceSchedulerQueueActorRebase.Phases V who(SourceSchedulerDeferredCallerState.shared V s)(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerDeferredCallerState.shared V s)next)).
 { split.
   - change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(raw s))who).
     rewrite(SourceDeferredTreeAwait.observed_count _ ref event next Observe);reflexivity.
   - change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(raw s))who).
     rewrite(SourceDeferredCountAwait.observed_count _ ref event next Observe);eapply SourceTypedRefQuietTicks.preserved;[exact(outside_count s Outside Quiet)|exact Tick]. }
 split;[eapply SourceSchedulerQueueActorRebase.valid;[exact After|exact Phases| |exact Valid]|eapply SourceSchedulerQueueActorRebase.quiet;[exact Phases|exact Quiet]].
 intro Before;change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))who=SourceSchedulerMutex.Acquiring).
 rewrite(SourceDeferredMutexProjection.count_observed _ ref event next Observe);exact Before.
Qed.
Theorem inactive_tree hash base gate ds jobs s caller ref event next:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerActorQuiet.Valid V who s->SourceSchedulerActorQuiet.OutsideTree V s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_tree(raw s)ref event=Some next->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(target s next) /\ SourceSchedulerActorQuiet.Valid V who(target s next).
Proof.
 intros Valid Quiet Outside Tick Observe.
 pose proof(SourceSchedulerQueueActorState.caller_shared_valid V who hash base gate ds jobs s Valid)as Shared.
 assert(Body:SourceDeferredRawFrames.Body(raw s)next).
 { split;[eapply SourceDeferredConcurrentExecution.tree_tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.tree_observed;exact Observe]. }
 pose proof(proj2(SourceSchedulerDeferredActions.lifted V hash base gate ds jobs _ next Shared Body))as After.
 assert(Phases:SourceSchedulerQueueActorRebase.Phases V who(SourceSchedulerDeferredCallerState.shared V s)(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerDeferredCallerState.shared V s)next)).
 { split.
   - change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(raw s))who).
     rewrite(SourceDeferredTreeAwait.observed_tree _ ref event next Observe);eapply SourceTypedRefQuietTicks.preserved;[exact(outside_tree s Outside Quiet)|exact Tick].
   - change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(raw s))who).
     rewrite(SourceDeferredCountAwait.observed_tree _ ref event next Observe);reflexivity. }
 split;[eapply SourceSchedulerQueueActorRebase.valid;[exact After|exact Phases| |exact Valid]|eapply SourceSchedulerQueueActorRebase.quiet;[exact Phases|exact Quiet]].
 intro Before;change(SourceSchedulerMutex.threads(SourceSchedulerDeferredLock.mutex(SourceDeferredConcurrentRefs.control next))who=SourceSchedulerMutex.Acquiring).
 rewrite(SourceDeferredMutexProjection.tree_observed _ ref event next Observe);exact Before.
Qed.
Theorem count hash base gate ds jobs s caller ref event next:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerActorQuiet.Valid V who s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.count_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_count(raw s)ref event=Some next->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(target s next) /\ SourceSchedulerActorQuiet.Valid V who(target s next).
Proof.
 destruct s as[shared program|s|s|s|s];intros Valid Quiet Tick Observe.
 - eapply inactive_count;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
 - assert(Actual:SourceSchedulerCountReadCaller.Step V who hash base gate ds jobs s(SourceSchedulerCountReadCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerCountReadCaller.shared V s)next)(SourceSchedulerCountReadCaller.control V s))).
   { apply SourceSchedulerCountReadCaller.raw;[eapply SourceDeferredCountAwait.tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.count_observed;exact Observe]. }
   pose proof(SourceSchedulerDeferredCallerSteps.read V who hash base gate ds jobs _ _ Actual)as Step.
   split;[eapply SourceSchedulerDeferredCallerPreservation.preserved;[exact Valid|exact Step]|].
   eapply SourceSchedulerActorQuiet.one;[exact Step| |exact Quiet];split;[intros _|intro Impossible;contradiction].
   change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(raw(SourceSchedulerDeferredCallerState.Reading V s)))who);rewrite(SourceDeferredTreeAwait.observed_count _ ref event next Observe);reflexivity.
 - eapply inactive_count;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
 - assert(Actual:SourceSchedulerCountModifyCaller.Step V who hash base gate ds jobs s(SourceSchedulerCountModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerCountModifyCaller.shared V s)next)(SourceSchedulerCountModifyCaller.control V s))).
   { apply SourceSchedulerCountModifyCaller.raw;[eapply SourceDeferredCountModifyAwait.tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.count_observed;exact Observe]. }
   pose proof(SourceSchedulerDeferredCallerSteps.count V who hash base gate ds jobs _ _ Actual)as Step.
   split;[eapply SourceSchedulerDeferredCallerPreservation.preserved;[exact Valid|exact Step]|].
   eapply SourceSchedulerActorQuiet.one;[exact Step| |exact Quiet];split;[intros _|intro Impossible;contradiction].
   change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.tree_ref(raw(SourceSchedulerDeferredCallerState.Counting V s)))who);rewrite(SourceDeferredTreeAwait.observed_count _ ref event next Observe);reflexivity.
 - eapply inactive_count;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
Qed.
Theorem tree hash base gate ds jobs s caller ref event next:
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs s->SourceSchedulerActorQuiet.Valid V who s->
 SourceTypedRefProtocol.tick caller(SourceDeferredConcurrentRefs.tree_ref(raw s))=Some(ref,event)->SourceDeferredConcurrentRefs.observe_tree(raw s)ref event=Some next->
 SourceSchedulerDeferredCallerState.Valid V who hash base gate ds jobs(target s next) /\ SourceSchedulerActorQuiet.Valid V who(target s next).
Proof.
 destruct s as[shared program|s|s|s|s];intros Valid Quiet Tick Observe.
 - eapply inactive_tree;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
 - eapply inactive_tree;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
 - assert(Actual:SourceSchedulerTreeModifyCaller.Step V who hash base gate ds jobs s(SourceSchedulerTreeModifyCaller.mkState V(SourceSchedulerRawDeferredInterleave.raw V(SourceSchedulerTreeModifyCaller.shared V s)next)(SourceSchedulerTreeModifyCaller.control V s))).
   { apply SourceSchedulerTreeModifyCaller.raw;[eapply SourceDeferredTreeAwait.tick;[exact Tick|exact Observe]|eapply SourceDeferredRawFrames.tree_observed;exact Observe]. }
   pose proof(SourceSchedulerDeferredCallerSteps.tree V who hash base gate ds jobs _ _ Actual)as Step.
   split;[eapply SourceSchedulerDeferredCallerPreservation.preserved;[exact Valid|exact Step]|].
   eapply SourceSchedulerActorQuiet.one;[exact Step| |exact Quiet];split;[intro Impossible;contradiction|intros _].
   change(SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref next)who=SourceTypedRefProtocol.threads(SourceDeferredConcurrentRefs.count_ref(raw(SourceSchedulerDeferredCallerState.Tree V s)))who);rewrite(SourceDeferredCountAwait.observed_tree _ ref event next Observe);reflexivity.
 - eapply inactive_tree;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
 - eapply inactive_tree;[exact Valid|exact Quiet|exact I|exact Tick|exact Observe].
Qed.
End Payload.
End SourceSchedulerQueueActorTickFrames.
Print Assumptions SourceSchedulerQueueActorTickFrames.count.
Print Assumptions SourceSchedulerQueueActorTickFrames.tree.
