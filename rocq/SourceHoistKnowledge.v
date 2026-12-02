(** Marked-position facts for comparing mark-at-push and mark-at-pop
    closures without equating traversal order or duplicate occurrences. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistMarkLookup SourceHoistTargetBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistKnowledge.
Definition Known(target:SourceHoistWalk.Target)position:=exists index,nth_error target position=Some(Some index).
Theorem bound target position:Known target position->position<List.length target.
Proof. intros[index Found];apply nth_error_Some;rewrite Found;discriminate. Qed.
Theorem nth_known (target:SourceHoistWalk.Target) position index:
 nth position target None=Some index->nth_error target position=Some(Some index).
Proof.
 intro Read;destruct(nth_error target position)as[slot|]eqn:Found.
 - rewrite(nth_error_nth target position None Found)in Read;subst slot;reflexivity.
 - apply nth_error_None in Found;rewrite nth_overflow in Read by exact Found;discriminate.
Qed.
Theorem pending_false index target position:
 SourceHoistTargetBounds.TargetBelow(S index)target->
 SourceHoistWalk.pending index(nth position target None)=false<->Known target position.
Proof.
 intro Below;split.
 - intro Done;destruct(nth position target None)as[prior|]eqn:Read;[exists prior;apply nth_known;exact Read|discriminate].
 - intros[prior Found];rewrite(nth_error_nth target position None Found);cbn[SourceHoistWalk.pending].
   apply Nat.ltb_ge;unfold SourceHoistTargetBounds.TargetBelow in Below;rewrite Forall_forall in Below.
   specialize(Below(Some prior)(nth_error_In target position Found));cbn in Below;lia.
Qed.
Theorem mark_here target chosen index:
 chosen<List.length target->Known(SourceHoistWalk.mark chosen index target)chosen.
Proof. intro Bound;exists index;apply SourceHoistMarkLookup.mark_at;exact Bound. Qed.
Theorem mark_keeps target chosen index position:
 Known target position->Known(SourceHoistWalk.mark chosen index target)position.
Proof.
 intros Known;destruct(Nat.eq_dec position chosen)as[Same|Different].
 - subst position;apply mark_here;exact(bound target chosen Known).
 - destruct Known as[prior Found];exists prior;rewrite SourceHoistMarkLookup.mark_other by exact Different;exact Found.
Qed.
Theorem run_keeps index edges target stack final:
 SourceHoistWalk.Run index edges target stack final->forall position,Known target position->Known final position.
Proof.
 intro Run;induction Run;intros position Before;[exact Before|apply IHRun;exact Before|apply IHRun;apply mark_keeps;exact Before].
Qed.
End SourceHoistKnowledge.
Print Assumptions SourceHoistKnowledge.pending_false.
Print Assumptions SourceHoistKnowledge.run_keeps.
