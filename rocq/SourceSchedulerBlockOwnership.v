(** Ownership of the unconsumed suffixes of source cursor blocks.
    Allocation uses the actual monotonically advancing shared cursor;
    local consumption follows lo := lo + 1. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerBlockOwnership.
Definition Blocks:=nat->nat*nat.
Definition inside(block:nat*nat)key:=fst block<=key /\ key<snd block.
Definition replace(blocks:Blocks)owner block:=fun j=>if j=?owner then block else blocks j.
Lemma same blocks owner block:replace blocks owner block owner=block.
Proof. unfold replace;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma read_other blocks owner block j:j<>owner->replace blocks owner block j=blocks j.
Proof. intro Different;unfold replace;apply Nat.eqb_neq in Different;rewrite Different;reflexivity. Qed.
Definition Own frontier consumed(blocks:Blocks):=NoDup consumed /\ Forall(fun key=>key<frontier)consumed /\
 forall owner key,inside(blocks owner)key->key<frontier /\ ~In key consumed /\
 forall other,inside(blocks other)key->other=owner.
Theorem initial:Own 0[](fun _=>(0,0)).
Proof. split;[constructor|split;[constructor|intros owner key[Lower Upper];cbn in *;lia]]. Qed.
Theorem allocated frontier next consumed blocks owner:Own frontier consumed blocks->frontier<=next->
 Own next consumed(replace blocks owner(frontier,next)).
Proof.
 intros[Unique[Bounds Active]]Advance;split;[exact Unique|split].
 - rewrite Forall_forall in Bounds|-*;intros key Member;pose proof(Bounds key Member);lia.
 - intros who key At;destruct(Nat.eq_dec who owner)as[->|Different].
   + rewrite same in At;destruct At as[Lower Upper];cbn[fst snd]in Lower,Upper;split;[exact Upper|split].
     * intro Member;rewrite Forall_forall in Bounds;pose proof(Bounds key Member);lia.
     * intros other There;destruct(Nat.eq_dec other owner)as[->|Other];[reflexivity|].
       rewrite read_other in There by exact Other;destruct(Active other key There)as[Before _];lia.
   + rewrite read_other in At by exact Different;destruct(Active who key At)as[Bound[Fresh Sole]].
     split;[lia|split;[exact Fresh|]].
     intros other There;destruct(Nat.eq_dec other owner)as[->|Other].
     * rewrite same in There;destruct There as[Lower Upper];cbn[fst snd]in Lower,Upper;lia.
     * rewrite read_other in There by exact Other;apply Sole;exact There.
Qed.
Theorem shrunk frontier consumed blocks next:Own frontier consumed blocks->
 (forall owner key,inside(next owner)key->inside(blocks owner)key)->Own frontier consumed next.
Proof.
 intros[Unique[Bounds Active]]Included;split;[exact Unique|split;[exact Bounds|]].
 intros owner key At;destruct(Active owner key(Included owner key At))as[Bound[Fresh Sole]].
 split;[exact Bound|split;[exact Fresh|intros other There;apply Sole,Included;exact There]].
Qed.
Theorem consumed frontier used blocks next owner key:Own frontier used blocks->inside(blocks owner)key->
 (forall who value,inside(next who)value->inside(blocks who)value)->
 (forall who,~inside(next who)key)->Own frontier(key::used)next.
Proof.
 intros[Unique[Bounds Active]]At Included Removed;destruct(Active owner key At)as[Bound[Fresh Sole]].
 split;[constructor;assumption|split;[constructor;assumption|]].
 intros who value There;destruct(Active who value(Included who value There))as[ValueBound[ValueFresh ValueSole]].
 split;[exact ValueBound|split].
 - intros[Equal|Member];[subst value;exact(Removed who There)|exact(ValueFresh Member)].
 - intros other Other;apply ValueSole,Included;exact Other.
Qed.
Theorem advanced frontier used blocks owner lo hi:Own frontier used blocks->blocks owner=(lo,hi)->lo<hi->
 Own frontier(lo::used)(replace blocks owner(S lo,hi)).
Proof.
 intros Before At Nonempty;assert(Inside:inside(blocks owner)lo)by(rewrite At;unfold inside;cbn;lia).
 eapply consumed with(owner:=owner);[exact Before|exact Inside| |].
 - intros who key There;destruct(Nat.eq_dec who owner)as[->|Different].
   + rewrite same in There;rewrite At;unfold inside in *;cbn in *;lia.
   + rewrite read_other in There by exact Different;exact There.
 - intros who There;destruct(Nat.eq_dec who owner)as[->|Different].
   + rewrite same in There;unfold inside in There;cbn in There;lia.
   + rewrite read_other in There by exact Different;destruct Before as[_[_ Active]].
     destruct(Active owner lo Inside)as[_[_ Sole]];apply Different;apply Sole;exact There.
Qed.
Theorem skipped frontier used blocks owner lo hi:Own frontier used blocks->blocks owner=(lo,hi)->hi<=lo->
 Own frontier used(replace blocks owner(S lo,hi)).
Proof.
 intros Before At Empty;eapply shrunk;[exact Before|intros who key There].
 destruct(Nat.eq_dec who owner)as[->|Different].
 - rewrite same in There;unfold inside in There;cbn in There;lia.
 - rewrite read_other in There by exact Different;exact There.
Qed.
End SourceSchedulerBlockOwnership.
Print Assumptions SourceSchedulerBlockOwnership.advanced.
