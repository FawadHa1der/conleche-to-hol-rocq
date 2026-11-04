(** Every finite retained datum refers to the exact constructor and
    output position checked by the source loops, including empty/default
    groups outside the finite block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FlatBlockAccess CtorDataExtraction.
Import ListNotations.
Unset Implicit Arguments.
Module RecordedConstructorChecks.
Import BlockInstallation BlockPositivity.
Theorem triple_nth_right:forall X Y Z(p:X->Y->Z->Prop)xs ys zs,
  ConstructorDataExtraction.ListTriple p xs ys zs->forall j z,nth_error zs j=Some z->exists x y,
    nth_error xs j=Some x /\nth_error ys j=Some y /\p x y z.
Proof.
  intros X Y Z p xs ys zs ht;induction ht;intros[|j]z0 hz;try discriminate.
  - inversion hz;subst z0;exists x,y;auto.
  - exact(IHht j z0 hz).
Qed.
Theorem datum:forall ops env ctx holes ctors outs dss,
  ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env ctx holes))ctors outs dss->
  forall m d,In d(nth m dss[])->exists cs os j cv nf out,
    nth_error ctors m=Some cs /\nth_error outs m=Some os /\nth_error cs j=Some(cv,nf) /\
    nth_error os j=Some out /\ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)out d.
Proof.
  intros ops env ctx holes ctors outs dss ha m d hd.
  destruct(nth_error dss m)as[ds|]eqn:hs.
  - rewrite(nth_error_nth _ _ []hs)in hd;destruct(triple_nth_right _ _ _ _ _ _ _ ha m ds hs)as[cs[os[hc[ho hgroup]]]].
    apply In_nth_error in hd as[j hj];destruct(triple_nth_right _ _ _ _ _ _ _ hgroup j d hj)as[[cv nf][out[hca[hout hdata]]]].
    exists cs,os,j,cv,nf,out;auto.
  - apply nth_error_None in hs;rewrite nth_overflow in hd by exact hs;contradiction.
Qed.
End RecordedConstructorChecks.
Print Assumptions RecordedConstructorChecks.datum.
