(** Source positivity nodes read back with the checker's actual hole
    substitution. The image of a parameter stays a parameter; every hole
    below the stack depth has an application image, stable under adding
    more frames. Closure is proved for arbitrary nested stacks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockPositivity NestedPosDeriv SourcePosTree
  GeneratedPrefixClosed SourceFlatTableClosed.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeReadback.
Import BlockPositivity NestedPositivity GeneratedPrefixClosed.
Definition readback ctx occ e:=replaceFVars(nestHoleImg ctx occ)e.
Definition image ctx occ i:=if i<?ctxNumParams ctx then EFVar i(ESort LZero)
  else match nestHoleImg ctx occ i with Some e=>e|None=>ESort LZero end.
Lemma below_parameters:forall ctx i,i<ctxNumParams ctx->forall occ,nestHoleImg ctx occ i=None.
Proof.
  intros ctx i bound occ;induction occ as[|h occ ih];cbn[nestHoleImg].
  - assert((ctxNumParams ctx<=?i)=false)by(apply Nat.leb_gt;lia);rewrite H;reflexivity.
  - assert((i=?hiAt ctx(length occ))=false)by(apply Nat.eqb_neq;unfold hiAt;lia);rewrite H;exact ih.
Qed.
Lemma suffix:forall ctx extra occ i,i<hiAt ctx(length occ)->
  nestHoleImg ctx(extra++occ)i=nestHoleImg ctx occ i.
Proof.
  intros ctx extra;induction extra as[|h extra ih];intros occ i bound;[reflexivity|].
  cbn[app nestHoleImg];assert((i=?hiAt ctx(length(extra++occ)))=false)
    by(apply Nat.eqb_neq;rewrite length_app;unfold hiAt in *;lia).
  rewrite H;exact(ih occ i bound).
Qed.
Lemma image_suffix:forall ctx extra occ i,i<hiAt ctx(length occ)->image ctx(extra++occ)i=image ctx occ i.
Proof. intros ctx extra occ i bound;unfold image;rewrite suffix by exact bound;reflexivity. Qed.
Lemma hole_present:forall ctx occ i,ctxNumParams ctx<=i->i<hiAt ctx(length occ)->
  exists e,nestHoleImg ctx occ i=Some e.
Proof.
  intros ctx occ;induction occ as[|h occ ih];intros i low high;cbn[nestHoleImg].
  - assert((ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact low).
    assert((i<?hiAt ctx 0)=true)by(apply Nat.ltb_lt;exact high).
    rewrite H,H0;eexists;reflexivity.
  - destruct(i=?hiAt ctx(length occ))eqn:equal;[eexists;reflexivity|].
    apply Nat.eqb_neq in equal;apply ih;[exact low|unfold hiAt in *;cbn[length]in high;lia].
Qed.
Definition ClosedStack occ:=Forall(fun h=>Forall Closed(keyArgs(holeKey h)))occ.
Theorem holes_closed:forall ctx,Forall Closed(ctxParams ctx)->forall occ,ClosedStack occ->
  forall i e,nestHoleImg ctx occ i=Some e->Closed e.
Proof.
  intros ctx parameters occ;induction occ as[|h occ ih];intros stack i e found.
  - exact(SourceFlatTableClosed.images_closed ctx parameters i e found).
  - inversion stack as[|? ? args rest];subst;cbn[nestHoleImg]in found.
    destruct(i=?hiAt ctx(length occ));[|exact(ih rest i e found)].
    inversion found;subst;apply apps_closed;[reflexivity|].
    apply Forall_forall;intros x member;apply in_map_iff in member as[a[<- member]].
    unfold Closed;rewrite SourceFlatTableClosed.replace_bound by exact(ih rest).
    exact(proj1(Forall_forall _ _)args a member).
Qed.
Theorem image_closed:forall ctx occ,Forall Closed(ctxParams ctx)->ClosedStack occ->forall i,Closed(image ctx occ i).
Proof.
  intros ctx occ parameters stack i;unfold image;destruct(i<?ctxNumParams ctx);[reflexivity|].
  destruct(nestHoleImg ctx occ i)as[e|]eqn:found;[exact(holes_closed ctx parameters occ stack i e found)|reflexivity].
Qed.
End SourceNodeReadback.
Print Assumptions SourceNodeReadback.holes_closed.
