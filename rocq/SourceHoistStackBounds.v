(** The work stack contains distinct marked positions. An unmarked valid
    successor therefore has room in the same finite declaration universe. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceHoistWalk SourceHoistMarkLookup.
Import ListNotations.
Unset Implicit Arguments.
Module SourceHoistStackBounds.
Definition Marked(target:SourceHoistWalk.Target)(stack:list nat):=
 forall position,In position stack->exists index,nth_error target position=Some(Some index).
Theorem empty target:Marked target[].
Proof. intros position Member;contradiction. Qed.
Theorem fresh target stack chosen:
 Marked target stack->nth_error target chosen=Some None->~In chosen stack.
Proof. intros Marked Empty Member;destruct(Marked chosen Member)as[index Found];rewrite Empty in Found;discriminate. Qed.
Theorem room bound stack chosen:
 NoDup stack->Forall(fun position=>position<bound)stack->chosen<bound->~In chosen stack->List.length stack<bound.
Proof.
 intros Distinct Bounded Chosen Fresh.
 assert(All:NoDup(chosen::stack))by(constructor;assumption).
 assert(Inside:incl(chosen::stack)(seq 0 bound)).
 { intros position[Same|Member];apply in_seq;split;[lia|subst position;exact Chosen|lia|].
   rewrite Forall_forall in Bounded;exact(Bounded position Member). }
 pose proof(NoDup_incl_length All Inside)as Size;rewrite seq_length in Size;cbn[List.length]in Size;lia.
Qed.
Theorem marked_bound target stack:
 Marked target stack->Forall(fun position=>position<List.length target)stack.
Proof.
 intros Marked;rewrite Forall_forall;intros position Member.
 destruct(Marked position Member)as[index Found];apply nth_error_Some;rewrite Found;discriminate.
Qed.
Theorem fresh_room target stack chosen:
 Marked target stack->NoDup stack->nth_error target chosen=Some None->List.length stack<List.length target.
Proof.
 intros Marks Distinct Empty;apply(room(List.length target)stack chosen).
 - exact Distinct.
 - exact(marked_bound target stack Marks).
 - apply nth_error_Some;rewrite Empty;discriminate.
 - exact(fresh target stack chosen Marks Empty).
Qed.
Theorem mark_preserves target stack chosen index:
 Marked target stack->chosen<List.length target->Marked(SourceHoistWalk.mark chosen index target)stack.
Proof.
 intros Marks Bound position Member;destruct(Nat.eq_dec position chosen)as[Same|Different].
 - subst position;exists index;apply SourceHoistMarkLookup.mark_at;exact Bound.
 - rewrite SourceHoistMarkLookup.mark_other by exact Different;exact(Marks position Member).
Qed.
Theorem push target stack chosen index:
 Marked target stack->NoDup stack->nth_error target chosen=Some None->
 Marked(SourceHoistWalk.mark chosen index target)(stack++[chosen])/\NoDup(stack++[chosen]).
Proof.
 intros Marks Distinct Empty.
 assert(Bound:chosen<List.length target)by(apply nth_error_Some;rewrite Empty;discriminate).
 assert(Fresh:~In chosen stack)by(exact(fresh target stack chosen Marks Empty)).
 split.
 - intros position Member;apply in_app_or in Member;destruct Member as[Old|[Same|Impossible]].
   + exact(mark_preserves target stack chosen index Marks Bound position Old).
   + subst position;exists index;apply SourceHoistMarkLookup.mark_at;exact Bound.
   + contradiction.
 - rewrite<-(rev_involutive(stack++[chosen]));apply NoDup_rev;rewrite rev_app_distr;cbn[rev app];constructor.
   + intro Member;apply Fresh;apply in_rev;exact Member.
   + apply NoDup_rev;exact Distinct.
Qed.
End SourceHoistStackBounds.
Print Assumptions SourceHoistStackBounds.fresh_room.
Print Assumptions SourceHoistStackBounds.push.
