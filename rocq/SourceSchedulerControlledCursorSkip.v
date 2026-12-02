(** At a saturated fresh claim, nextReady increments its local lo without
    invoking any dependency counter. This is the exact pure cursor step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourceSchedulerLocalCursor SourceSchedulerBlockOwnership
 SourceSchedulerQueueActorCounterTicks SourceSchedulerQueueActorState
 SourceSchedulerQueueActorExecution SourceSchedulerQueueActorRouting
 SourceSchedulerGlobalState SourceSchedulerGlobalSteps SourceSchedulerRecordTrace
 SourceSchedulerCursorRecordEntry.
Unset Implicit Arguments.
Module SourceSchedulerControlledCursorSkip.
Module W:=SourceSchedulerLocalCursor.
Module CT:=SourceSchedulerQueueActorCounterTicks.
Module CE:=SourceSchedulerCursorRecordEntry.
Module GS:=SourceSchedulerGlobalSteps.
Section Payload.
Context(V:Type).
Definition changed who before:=CT.advanced V before None None
 (GS.walked V(CT.scheduler V before)(W.skip who(CE.cursor V before)))None.
Definition Call who before after:=
 snd(W.blocks(CE.cursor V before)who)<=fst(W.blocks(CE.cursor V before)who) /\
 after=changed who before.
Theorem actual hash base gate ds jobs who before after:Call who before after->
 SourceSchedulerRecordTrace.Primitive V hash base gate ds jobs before after.
Proof.
 intros[Empty After];subst after;eapply SourceSchedulerRecordTrace.primitive_more.
 - apply SourceSchedulerQueueActorExecution.routing;apply SourceSchedulerQueueActorRouting.scheduler;
   apply GS.cursor_skip;exact Empty.
 - reflexivity.
 - constructor.
Qed.
Theorem block who before after low high:Call who before after->
 W.blocks(CE.cursor V before)who=(low,high)->W.blocks(CE.cursor V after)who=(S low,high).
Proof.
 intros[Empty After]Block;subst after;change(W.blocks(W.skip who(CE.cursor V before))who=(S low,high)).
 unfold W.skip;rewrite Block;cbn[W.blocks];apply SourceSchedulerBlockOwnership.same.
Qed.
Theorem complete who before low high:W.blocks(CE.cursor V before)who=(low,high)->high<=low->
 exists after,Call who before after.
Proof. intros Block Empty;exists(changed who before);split;[rewrite Block;exact Empty|reflexivity]. Qed.
End Payload.
End SourceSchedulerControlledCursorSkip.
Print Assumptions SourceSchedulerControlledCursorSkip.actual.
Print Assumptions SourceSchedulerControlledCursorSkip.complete.
