(** Mark-at-push notes retain queued work and queue every newly marked
    position. The invariant does not assume a traversal order or uniqueness
    of the input references. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistIndex SourceHoistTargetBounds SourceHoistNoteFold
 SourceHoistKnowledge SourceHoistClosureReady SourceHoistNoteKnowledge SourceHoistTargetShape.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistNoteQueue.
Import SourceHoistKnowledge SourceHoistNoteKnowledge.
Theorem step_keeps index current found target stack position:
 In position stack->In position(snd(SourceHoistNoteFold.step index current found target stack)).
Proof.
 intro Member;destruct found as[chosen|];[|exact Member].
 unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[snd];[apply in_or_app;left|];exact Member.
Qed.
Theorem step_new index current found target stack position:
 Known(fst(SourceHoistNoteFold.step index current found target stack))position->
 Known target position\/In position(snd(SourceHoistNoteFold.step index current found target stack)).
Proof.
 destruct found as[chosen|];[|intro Before;left;exact Before].
 unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[fst snd].
 - intro Marked;destruct(SourceHoistClosureReady.mark_cases target chosen index position Marked)as[Same|Old].
   + subst position;right;apply in_or_app;right;left;reflexivity.
   + left;exact Old.
 - intro Before;left;exact Before.
Qed.
Theorem step_members index current found target stack position:
 In position(snd(SourceHoistNoteFold.step index current found target stack))->
 In position stack\/Pick index current found position.
Proof.
 destruct found as[chosen|];[|intro Old;left;exact Old].
 unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen))eqn:Active;cbn[snd].
 - intro Member;apply in_app_or in Member;destruct Member as[Old|[Same|Empty]].
   + left;exact Old.
   + subst position;right;exact(eligible_pick index current target chosen Active).
   + contradiction.
 - intro Old;left;exact Old.
Qed.
Theorem step_old index current found target stack position:
 Known target position->In position(snd(SourceHoistNoteFold.step index current found target stack))->In position stack.
Proof.
 intros[value Read];destruct found as[chosen|];[|exact(fun Member=>Member)].
 destruct(Nat.eq_dec position chosen)as[Same|Different].
 - subst chosen;rewrite(SourceHoistNoteFold.marked_skip index current target stack position value Read);exact(fun Member=>Member).
 - unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[snd];[|exact(fun Member=>Member)].
   intro Member;apply in_app_or in Member;destruct Member as[Old|[Same|Empty]];[exact Old|congruence|contradiction].
Qed.
Theorem old lookup index current names:forall target stack position,
 Known target position->In position(snd(SourceHoistNoteFold.notes lookup index current names target stack))->In position stack.
Proof.
 induction names as[|name names IH];intros target stack position KnownBefore Member;cbn[SourceHoistNoteFold.notes snd]in Member;[exact Member|].
 assert(Middle:Known(fst(SourceHoistNoteFold.step index current(SourceHoistIndex.get lookup name)target stack))position).
 { destruct KnownBefore as[value Read];exists value;apply SourceHoistTargetShape.step_keeps;exact Read. }
 apply(step_old index current(SourceHoistIndex.get lookup name)target stack position KnownBefore).
 exact(IH _ _ position Middle Member).
Qed.
Theorem keeps lookup index current names:forall target stack position,
 In position stack->In position(snd(SourceHoistNoteFold.notes lookup index current names target stack)).
Proof.
 induction names;intros target stack position Member;cbn[SourceHoistNoteFold.notes snd];[exact Member|apply IHnames;apply step_keeps;exact Member].
Qed.
Theorem newly_marked lookup index current names:forall target stack position,
 Known(fst(SourceHoistNoteFold.notes lookup index current names target stack))position->
 Known target position\/In position(snd(SourceHoistNoteFold.notes lookup index current names target stack)).
Proof.
 induction names as[|name names IH];intros target stack position Marked;cbn[SourceHoistNoteFold.notes fst snd]in *;[left;exact Marked|].
 destruct(IH _ _ position Marked)as[Middle|Queued];[|right;exact Queued].
 destruct(step_new index current(SourceHoistIndex.get lookup name)target stack position Middle)as[Old|Pending].
 - left;exact Old.
 - right;apply keeps;exact Pending.
Qed.
Theorem members lookup index current names:forall target stack position,
 In position(snd(SourceHoistNoteFold.notes lookup index current names target stack))->
 In position stack\/Introduced lookup index current names position.
Proof.
 induction names as[|name names IH];intros target stack position Member;cbn[SourceHoistNoteFold.notes fst snd]in *;[left;exact Member|].
 destruct(IH _ _ position Member)as[Middle|Tail].
 - destruct(step_members index current(SourceHoistIndex.get lookup name)target stack position Middle)as[Old|New].
   + left;exact Old.
   + right;apply introduced_cons;left;exact New.
 - right;apply introduced_cons;right;exact Tail.
Qed.
Theorem step_below index current found target stack:
 SourceHoistTargetBounds.TargetBelow(S index)target->
 SourceHoistTargetBounds.TargetBelow(S index)(fst(SourceHoistNoteFold.step index current found target stack)).
Proof.
 intro Below;destruct found as[chosen|];[|exact Below].
 unfold SourceHoistNoteFold.step;destruct(SourceHoistNoteFold.eligible index current target(Some chosen));cbn[fst];[apply SourceHoistTargetBounds.mark;[exact Below|lia]|exact Below].
Qed.
Theorem below lookup index current names:forall target stack,
 SourceHoistTargetBounds.TargetBelow(S index)target->
 SourceHoistTargetBounds.TargetBelow(S index)(fst(SourceHoistNoteFold.notes lookup index current names target stack)).
Proof.
 induction names;intros target stack Before;cbn[SourceHoistNoteFold.notes fst];[exact Before|apply IHnames,step_below;exact Before].
Qed.
End SourceHoistNoteQueue.
Print Assumptions SourceHoistNoteQueue.newly_marked.
Print Assumptions SourceHoistNoteQueue.members.
