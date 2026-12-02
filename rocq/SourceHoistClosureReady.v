(** Source closure exhausts the pending work list and closes every newly
    marked node, without requiring an order or a multiplicity for edges. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistMarkLookup SourceHoistTargetBounds SourceHoistKnowledge.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistClosureReady.
Import SourceHoistKnowledge.
Definition Accounts target stack position:=Known target position\/In position stack.
Definition Covers before edges target stack:=forall position,Known target position->
 Known before position\/forall next,In next(edges position)->Accounts target stack next.
Definition ClosedExcept before edges target:=forall position,Known target position->
 Known before position\/forall next,In next(edges position)->Known target next.
Lemma mark_cases target chosen index position:
 Known(SourceHoistWalk.mark chosen index target)position->position=chosen\/Known target position.
Proof.
 intro After;destruct(Nat.eq_dec position chosen)as[Same|Different];[left;exact Same|right].
 destruct After as[prior Read];exists prior;rewrite SourceHoistMarkLookup.mark_other in Read by exact Different;exact Read.
Qed.
Lemma accounts_pop target chosen rest position:
 Known target chosen->Accounts target(chosen::rest)position->Accounts target rest position.
Proof.
 intros KnownChosen[Before|[Same|Tail]];[left;exact Before|subst position;left;exact KnownChosen|right;exact Tail].
Qed.
Lemma accounts_visit target chosen index edges rest position:
 chosen<List.length target->Accounts target(chosen::rest)position->
 Accounts(SourceHoistWalk.mark chosen index target)(rev(edges chosen)++rest)position.
Proof.
 intros Bound[Before|[Same|Tail]].
 - left;apply mark_keeps;exact Before.
 - subst position;left;apply mark_here;exact Bound.
 - right;apply in_or_app;right;exact Tail.
Qed.
Lemma covers_pop before edges target chosen rest:
 Known target chosen->Covers before edges target(chosen::rest)->Covers before edges target rest.
Proof.
 intros KnownChosen Cover position Marked;destruct(Cover position Marked)as[Old|Children];[left;exact Old|right].
 intros next Edge;apply accounts_pop with(chosen:=chosen);[exact KnownChosen|exact(Children next Edge)].
Qed.
Lemma covers_visit before edges target chosen index rest:
 chosen<List.length target->Covers before edges target(chosen::rest)->
 Covers before edges(SourceHoistWalk.mark chosen index target)(rev(edges chosen)++rest).
Proof.
 intros Bound Cover position Marked;destruct(mark_cases target chosen index position Marked)as[Same|OldMarked].
 - subst position;right;intros next Edge;right;apply in_or_app;left;apply in_rev;rewrite rev_involutive;exact Edge.
 - destruct(Cover position OldMarked)as[Old|Children];[left;exact Old|right].
   intros next Edge;apply accounts_visit;[exact Bound|exact(Children next Edge)].
Qed.
Theorem exhausted before roots index edges target stack final:
 SourceHoistWalk.Run index edges target stack final->forall size,
 SourceHoistTargetBounds.TargetBelow(S index)target->List.length target=size->
 (forall position,position<size->Forall(fun next=>next<size)(edges position))->
 Forall(fun position=>position<size)stack->Covers before edges target stack->
 (forall position,In position roots->Accounts target stack position)->
 ClosedExcept before edges final/\forall position,In position roots->Known final position.
Proof.
 intro Run;induction Run;intros size Below Length Bounds Stack Cover Roots.
 - split.
   + intros position Marked;destruct(Cover position Marked)as[Old|Children];[left;exact Old|right].
     intros next Edge;destruct(Children next Edge)as[KnownNext|Empty];[exact KnownNext|contradiction].
   + intros position Root;destruct(Roots position Root)as[KnownRoot|Empty];[exact KnownRoot|contradiction].
 - assert(KnownChosen:Known target k)by(apply(proj1(pending_false index target k Below));assumption).
   inversion Stack as[|head tail Head Tail];subst head tail.
   apply(IHRun size Below Length Bounds Tail).
   + apply covers_pop with(chosen:=k);assumption.
   + intros position Root;apply accounts_pop with(chosen:=k);[exact KnownChosen|exact(Roots position Root)].
 - inversion Stack as[|head tail Head Tail];subst head tail.
   assert(Bound:k<List.length target)by lia.
   apply(IHRun size).
   + apply SourceHoistTargetBounds.mark;[exact Below|lia].
   + rewrite SourceHoistWalk.mark_length;exact Length.
   + exact Bounds.
   + apply Forall_app;split;[apply Forall_rev;apply Bounds;exact Head|exact Tail].
   + apply covers_visit;[exact Bound|exact Cover].
   + intros position Root;apply accounts_visit;[exact Bound|exact(Roots position Root)].
Qed.
End SourceHoistClosureReady.
Print Assumptions SourceHoistClosureReady.exhausted.
