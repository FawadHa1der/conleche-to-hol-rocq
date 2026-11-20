(** Every contributed in-bounds result remains present after source merge.
    Exact worker provenance makes repeated writes agree even on errors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import CachedPending CachedPoolResults CachedPoolRowOrigins CachedPoolMergeOrigins ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPoolMergePresence.
Definition Filled A(tab:list(option A))k:=exists r,nth_error tab k=Some(Some r).
Lemma put_old A tab i r k:Filled A tab k->Filled A(CachedPoolResults.put A tab(i,r))k.
Proof.
 intros[value At];unfold CachedPoolResults.put;cbn[fst snd];unfold Filled;rewrite ExportRoundsSet.lookup.
 destruct(k=?i)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst k.
   assert(Inside:(i<?length tab)=true)by(apply Nat.ltb_lt,nth_error_Some;rewrite At;discriminate).
   rewrite Inside;exists r;reflexivity.
 - exists value;exact At.
Qed.
Lemma put_here A tab k r:k<length tab->Filled A(CachedPoolResults.put A tab(k,r))k.
Proof.
 intro Bound;exists r;unfold CachedPoolResults.put;cbn[fst snd];rewrite ExportRoundsSet.lookup,Nat.eqb_refl.
 apply Nat.ltb_lt in Bound;rewrite Bound;reflexivity.
Qed.
Lemma rows_old A rs:forall tab k,Filled A tab k->Filled A(fold_left(CachedPoolResults.put A)rs tab)k.
Proof.
 induction rs as[|[i r]rs IH];intros tab k Before;[exact Before|cbn[fold_left];apply IH,put_old;exact Before].
Qed.
Lemma rows_member A rs:forall tab k r,k<length tab->In(k,r)rs->Filled A(fold_left(CachedPoolResults.put A)rs tab)k.
Proof.
 induction rs as[|[i value]rs IH];intros tab k r Bound Member;[contradiction|].
 destruct Member as[Equal|Later];cbn[fold_left].
 - inversion Equal;subst i value;apply rows_old,put_here;exact Bound.
 - apply IH with(r:=r);[unfold CachedPoolResults.put;rewrite ExportRoundsSet.size;exact Bound|exact Later].
Qed.
Lemma merge_old A groups:forall tab k,Filled A tab k->Filled A(CachedPoolResults.merge A tab groups)k.
Proof.
 induction groups;intros tab k Before;[exact Before|cbn[CachedPoolResults.merge];apply IHgroups,rows_old;exact Before].
Qed.
Theorem merge_member A groups:forall tab k r,k<length tab->In(k,r)(concat groups)->
 Filled A(CachedPoolResults.merge A tab groups)k.
Proof.
 induction groups as[|rs groups IH];intros tab k r Bound Member;[contradiction|].
 cbn[concat]in Member;apply in_app_iff in Member as[Here|Later];cbn[CachedPoolResults.merge].
 - apply merge_old;apply rows_member with(r:=r);assumption.
 - apply IH with(r:=r);[rewrite CachedPoolResults.rows_size;exact Bound|exact Later].
Qed.
Theorem exact_row mode fe pcs groups k r:Forall(CachedPoolRowOrigins.Rows mode fe pcs)groups->
 In(k,r)(concat groups)->nth_error(CachedPoolResults.merge(CachedPending.Result nat)(repeat None(length pcs))groups)k=Some(Some r).
Proof.
 intros Groups Member.
 assert(Value:CachedPoolRowOrigins.Origin mode fe pcs k r).
 {apply in_concat in Member as[rs[Group Row]].
  apply Forall_forall with(x:=rs)in Groups;[|exact Group].
  apply Forall_forall with(x:=(k,r))in Groups;[exact Groups|exact Row]. }
 destruct Value as[pc[At Value]].
 assert(Bound:k<length(repeat(@None(CachedPending.Result nat))(length pcs))).
 {rewrite repeat_length;apply nth_error_Some;rewrite At;discriminate. }
 destruct(merge_member(CachedPending.Result nat)groups(repeat None(length pcs))k r Bound Member)as[out Found].
 pose proof(CachedPoolMergeOrigins.merge mode fe pcs groups(repeat None(length pcs))Groups
  (CachedPoolMergeOrigins.initial mode fe pcs(length pcs)))as Origins.
 destruct(Origins k out Found)as[other[At' Result]].
 rewrite At in At';injection At';intro;subst other;rewrite Value,Result in *;exact Found.
Qed.
End CachedPoolMergePresence.
Print Assumptions CachedPoolMergePresence.exact_row.
