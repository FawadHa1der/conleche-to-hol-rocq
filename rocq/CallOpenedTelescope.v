(** Opening the actual restored call telescope gives domain-by-domain
    substitution on the progressively opened positivity path. The old
    variables are substituted once; its new binders are shifted. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  FlatPosMono U4Slots RestoredTelescopeSyntax RestoredRecursivePath
  CallSubstitutionSyntax CallTelescopeTie.
Import ListNotations.
Unset Implicit Arguments.
Module CallOpenedTelescope.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck FlatPositivityMono
  RestoredTelescopeSyntax CallSubstitutionSyntax.
Definition Images(f:nat->option Expr)b D s d:=forall i ty,i<d->
  ErasedEq(replaceFVars f(EFVar i ty))(substFvars b D s(EFVar i ty)).
Lemma reading:forall f b D s d,Images f b D s d->forall e,fvarRange e<=d->
  ErasedEq(replaceFVars f e)(substFvars b D s e).
Proof.
  intros f b D s d images e;induction e;intro range;cbn[fvarRange]in range;
    unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars substFvars];try reflexivity.
  - apply images;lia.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by lia;reflexivity.
Qed.
Lemma initial:forall ctx prog fvs i D,i<=length fvs->
  Images(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)(hiAt ctx(length prog)+i).
Proof. intros ctx prog fvs i D count v ty bound;apply dom_substitution;[exact count|cbn[fvarRange];lia]. Qed.
Lemma update_images:forall f b D s d dt ty,b<=d->dt=d-b+D->Images f b D s d->
  Images(update f d(EFVar dt ty))b D s(S d).
Proof.
  intros f b D s d dt ty low target images v ann bound;destruct(Nat.eq_dec v d)as[->|different].
  - cbn[replaceFVars];unfold update;rewrite Nat.eqb_refl.
    assert((d<?b)=false)by(apply Nat.ltb_ge;exact low);cbn[substFvars];rewrite H,target;reflexivity.
  - assert((v=?d)=false)by(apply Nat.eqb_neq;exact different).
    cbn[replaceFVars];unfold update;rewrite H;apply images;lia.
Qed.
Theorem fields:forall fs f b D s d dt,
  ConstructorU4Slots.FieldsScoped d fs->b<=d->dt=d-b+D->Images f b D s d->
  Forall2(fun a v=>ErasedEq(fvarTypeD v)(substFvars b D s a))fs
    (RestoredRecursivePath.restoredVars f d dt fs).
Proof.
  induction fs as[|a fs IH];intros f b D s d dt scopes low target images;[constructor|].
  destruct scopes as[[range bound]scopes];cbn[RestoredRecursivePath.restoredVars];constructor.
  - cbn[fvarTypeD];eapply reading;[exact images|exact range].
  - apply IH;[exact scopes|lia|lia|eapply update_images;eassumption].
Qed.
Theorem selected:forall ctx prog fvs i D ds,
  i<=length fvs->ConstructorU4Slots.FieldsScoped(hiAt ctx(length prog)+i)ds->
  let vs:=RestoredRecursivePath.restoredVars
    (imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)D ds in
  forall j a v,nth_error ds j=Some a->nth_error vs j=Some v->
    ErasedEq(fvarTypeD v)(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a).
Proof.
  intros ctx prog fvs i D ds count scopes vs j a v left right.
  eapply(CallTelescopeTie.forall2_nth Expr Expr
    (fun a v=>ErasedEq(fvarTypeD v)(substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)a))
    ds vs);[|exact left|exact right].
  apply fields;[exact scopes|lia|lia|apply initial;exact count].
Qed.
Theorem positions:forall fs f d dt j v,
  nth_error(RestoredRecursivePath.restoredVars f d dt fs)j=Some v->
  exists ty,v=EFVar(dt+j)ty.
Proof.
  induction fs as[|a fs IH];intros f d dt[|j]v selected;try discriminate.
  - cbn[RestoredRecursivePath.restoredVars nth_error]in selected;inversion selected;subst v;rewrite Nat.add_0_r;eexists;reflexivity.
  - cbn[RestoredRecursivePath.restoredVars nth_error]in selected.
    destruct(IH _ _ _ j v selected)as[ty ->];replace(S dt+j)with(dt+S j)by lia;eexists;reflexivity.
Qed.
Theorem final_images:forall fs f b D s d dt,b<=d->dt=d-b+D->Images f b D s d->
  Images(imagesAfter f d(RestoredRecursivePath.restoredVars f d dt fs))b D s(d+length fs).
Proof.
  induction fs as[|a fs IH];intros f b D s d dt low target images.
  - cbn[RestoredRecursivePath.restoredVars imagesAfter length];rewrite Nat.add_0_r;exact images.
  - cbn[RestoredRecursivePath.restoredVars imagesAfter length];replace(d+S(length fs))with(S d+length fs)by lia.
    apply IH;[lia|lia|eapply update_images;eassumption].
Qed.
Theorem leaf:forall ctx prog fvs i D ds e,
  i<=length fvs->fvarRange e<=hiAt ctx(length prog)+i+length ds->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)D ds in
  ErasedEq(replaceFVars(imagesAfter f(hiAt ctx(length prog)+i)vs)e)
    (substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)e).
Proof.
  intros ctx prog fvs i D ds e count range f vs;eapply reading;[|exact range].
  apply final_images;[lia|lia|apply initial;exact count].
Qed.
End CallOpenedTelescope.
Print Assumptions CallOpenedTelescope.selected.
