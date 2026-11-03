(** Finite semantic constructor data extracted from actual successful
    positivity runs. Existential elimination remains in Prop: this needs
    no added functional-choice assumption and accepts no semantic model. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity FieldWalkFacts CtorWalkFacts FlatBlockAccess.
Import ListNotations.
Unset Implicit Arguments.
Module ConstructorDataExtraction.
Import BlockInstallation BlockPositivity ConstructorFieldWalk ConstructorWalkFacts FlatBlockAccessibility.
Inductive ListTriple {X Y Z:Type}(p:X->Y->Z->Prop):list X->list Y->list Z->Prop :=
  | triple_nil : ListTriple p[][][]
  | triple_cons : forall x y z xs ys zs,p x y z -> ListTriple p xs ys zs -> ListTriple p(x::xs)(y::ys)(z::zs).
Lemma triple_lengths : forall X Y Z(p:X->Y->Z->Prop)xs ys zs,ListTriple p xs ys zs->length xs=length ys /\ length ys=length zs.
Proof. intros X Y Z p xs ys zs ht;induction ht;simpl;lia. Qed.
Lemma triple_nth : forall X Y Z(p:X->Y->Z->Prop)xs ys zs,ListTriple p xs ys zs->forall j x,nth_error xs j=Some x ->
  exists y z,nth_error ys j=Some y /\ nth_error zs j=Some z /\ p x y z.
Proof.
  intros X Y Z p xs ys zs ht;induction ht;intros[|j]x0 hx;simpl in hx;try discriminate.
  - inversion hx;subst;exists y,z;auto.
  - exact(IHht j x0 hx).
Qed.
Lemma triple_choose : forall X Y Z(p:X->Y->Z->Prop)xs ys,length xs=length ys ->
  (forall j x y,nth_error xs j=Some x->nth_error ys j=Some y->exists z,p x y z) ->
  exists zs,ListTriple p xs ys zs.
Proof.
  intros X Y Z p xs;induction xs as[|x xs ih];intros[|y ys]hl hp;simpl in hl;try discriminate.
  - exists[];constructor.
  - destruct(hp 0 x y eq_refl eq_refl)as[z hz].
    destruct(ih ys ltac:(lia)(fun j x y hx hy=>hp(S j)x y hx hy))as[zs hzs];exists(z::zs);constructor;assumption.
Qed.
Definition DatumMatches ops env ctx holes ca out d :=
  DatumChecked ops env ctx d /\ datumN d=snd ca /\
  out=(datumKinds d,closeTelescope(datumNormals d)(hiAt ctx 0)(datumResult d)) /\
  exists ty sortU,
    nestCrest(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes
      (instantiateLevels(cv_lparams(fst ca))(map LParam(ctxLps ctx))(cv_type(fst ca)))=Some(datumCrest d) /\
    opInfer ops env(hiAt ctx 0)(datumCrest d)=ret ty /\ opEnsureSort ops env(hiAt ctx 0)ty=ret sortU.
Lemma flatCtorD_datum : forall ops env ctx holes ca out,FlatCtorD ops env ctx holes ca out ->
  exists d,DatumMatches ops env ctx holes ca out d.
Proof.
  intros ops env ctx holes ca out hr;destruct hr as[crest[ty[su[ks[ads[nds[rest hr]]]]]]].
  destruct hr as[hc[ht[hu[hd[hu4[hh[ha he]]]]]]].
  exists(mkCtorDatum(snd ca)crest ks ads nds rest);split;[repeat split;assumption|split;[reflexivity|split;[exact he|exists ty,su;auto]]].
Qed.
Theorem nestCtors_flat_data : forall ops env ctx holes cs st outs st',
  nestCtors ctx ops env(fun crest=>nestPos ops env ctx(whnfWalkFuel crest))[](hiAt ctx 0)
    (map LParam(ctxLps ctx))(ctxParams ctx)(ctxNames ctx)holes cs st=ret(outs,st') ->
  forallb(fun out=>forallb kindFlat(fst out))outs=true ->
  exists ds,ListTriple(DatumMatches ops env ctx holes)cs outs ds.
Proof.
  intros ops env ctx holes cs st outs st' hr hk.
  destruct(nestCtors_runs _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr)as[hl hitems].
  apply triple_choose;[symmetry;exact hl|].
  intros j ca out hca hout;destruct(hitems j ca hca)as[out'[ho hc]];rewrite hout in ho;inversion ho;subst out'.
  apply flatCtorD_datum;apply ctorRun_flat_deriv;[exact hc|].
  apply forallb_forall with(x:=out)in hk;[exact hk|eapply nth_error_In;exact hout].
Qed.
Theorem nestRoot_flat_data : forall ops env ctx holes css st outs st',
  nestRoot ops env ctx holes css st=ret(outs,st') ->
  forallb(forallb(fun out=>forallb kindFlat(fst out)))outs=true ->
  exists ds,ListTriple(ListTriple(DatumMatches ops env ctx holes))css outs ds.
Proof.
  intros ops env ctx holes css st outs st' hr hk;destruct(nestRoot_inv _ _ _ _ _ _ _ _ hr)as[hl hitems].
  apply triple_choose;[symmetry;exact hl|].
  intros m cs os hcs hos;destruct(hitems m cs hcs)as[s0[os'[s1[hc ho]]]];rewrite hos in ho;inversion ho;subst os'.
  eapply nestCtors_flat_data;[exact hc|].
  apply forallb_forall with(x:=os)in hk;[exact hk|eapply nth_error_In;exact hos].
Qed.
Lemma kindsFlat_outputs : forall (outs : list(list(list NestFieldKind * Expr))),nestKindsFlat(map(map fst)outs)=true ->
  forallb(forallb(fun out=>forallb kindFlat(fst out)))outs=true.
Proof.
  intros outs hk;unfold nestKindsFlat in hk;apply forallb_forall;intros os hos.
  apply forallb_forall with(x:=map fst os)in hk;[|apply in_map;exact hos].
  apply forallb_forall;intros o ho;apply forallb_forall with(x:=fst o)in hk;[exact hk|apply in_map;exact ho].
Qed.
Theorem checkBlockPositivity_flat_data : forall ops env find p cvs css kinds normals st,
  checkBlockPositivity ops env find p cvs css=ret(kinds,(normals,st)) -> nestKindsFlat kinds=true ->
  exists ctx holes outs ds,
    blockNestCtx p cvs find=ret(ctx,holes) /\
    ListTriple(ListTriple(DatumMatches ops env ctx holes))css outs ds /\
    kinds=map(map fst)outs /\ normals=map(map snd)outs.
Proof.
  intros ops env find p cvs css kinds normals st hr hk.
  destruct(checkBlockPositivity_run _ _ _ _ _ _ _ _ _ hr)as[ctx[holes[outs[hc[hu[ho[hs[hks hns]]]]]]]].
  rewrite hks in hk;destruct(nestRoot_flat_data ops env ctx holes css emptyState outs st ho(kindsFlat_outputs outs hk))as[ds hd].
  exists ctx,holes,outs,ds;repeat split;assumption.
Qed.
End ConstructorDataExtraction.
Print Assumptions ConstructorDataExtraction.checkBlockPositivity_flat_data.
