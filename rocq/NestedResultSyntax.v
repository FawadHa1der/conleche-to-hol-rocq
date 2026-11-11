(** Exact result spines below a nested constructor's binders. The stored
    result head must be its canonical free-variable hole: a bound-variable
    head would contradict the raw telescope's binder bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity OpenTyping
  ReplacementSpines NestedPosDeriv NestedGroupSubstitution NestedGroupValuation NestedTelescopeSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NestedResultSyntax.
Import BlockInstallation BlockPositivity OpenTyping.
Lemma close_head:forall e d k,getAppFn(closeN d k e)=closeN d k(getAppFn e).
Proof. induction e;intros;cbn[closeN getAppFn];try reflexivity;apply IHe1. Qed.
Lemma close_args:forall e d k,getAppArgs(closeN d k e)=map(closeN d k)(getAppArgs e).
Proof. induction e;intros;cbn[closeN getAppArgs];try reflexivity;rewrite IHe1,map_app;reflexivity. Qed.
Lemma head_bounds:forall e,fvarRange(getAppFn e)<=fvarRange e/\bvarBound(getAppFn e)<=bvarBound e.
Proof. induction e;cbn[getAppFn fvarRange bvarBound]in *;intuition lia. Qed.
Theorem canonical_head:forall raw np k nf c indices,
  fvarRange raw<=np+k->bvarBound raw<=nf->c<k->
  closeN(np+k)nf raw=mkAppN(EBVar(nf+(k-1-c)))indices->
  exists ty,getAppFn raw=EFVar(np+c)ty.
Proof.
  intros raw np k nf c indices range bound member reading.
  pose proof(f_equal getAppFn reading)as head;rewrite close_head,ReplacementSpines.getAppFn_apps in head.
  pose proof(head_bounds raw)as[headrange headbound].
  destruct(getAppFn raw)eqn:form;cbn[closeN getAppFn]in head;try discriminate.
  - inversion head;subst;cbn[bvarBound]in headbound;lia.
  - inversion head;cbn[fvarRange]in headrange;assert(n=np+c)by lia;subst n;exists e;reflexivity.
Qed.
Theorem canonical_args:forall raw np k nf c indices,
  closeN(np+k)nf raw=mkAppN(EBVar(nf+(k-1-c)))indices->
  map(closeN(np+k)nf)(getAppArgs raw)=indices.
Proof.
  intros;pose proof(f_equal getAppArgs H)as args;rewrite close_args,ReplacementSpines.getAppArgs_apps in args;exact args.
Qed.
Lemma transform_apps:forall args head f ks us,
  NestedTelescopeSubstitution.transformed f ks us(mkAppN head args)=
  mkAppN(NestedTelescopeSubstitution.transformed f ks us head)(map(NestedTelescopeSubstitution.transformed f ks us)args).
Proof. induction args;intros;[reflexivity|cbn[mkAppN map];rewrite IHargs;reflexivity]. Qed.
Theorem transformed_args:forall raw i ty f ks us j annotation,
  getAppFn raw=EFVar i ty->f i=Some(EFVar j annotation)->
  getAppArgs(NestedTelescopeSubstitution.transformed f ks us raw)=
    map(NestedTelescopeSubstitution.transformed f ks us)(getAppArgs raw).
Proof.
  intros raw i ty f ks us j annotation head image.
  rewrite <-(mkAppN_getApp raw)at 1;rewrite transform_apps,head.
  unfold NestedTelescopeSubstitution.transformed at 1;cbn[instantiateLevels replaceFVars];rewrite image,ReplacementSpines.getAppArgs_apps;reflexivity.
Qed.
Theorem reordered_hole:forall names grp ds hi c,
  c<length names->(forall n,In n names->In n(map fst grp))->
  exists j ty,nestKeyMap ds(NestedGroupSubstitution.reorder names(map fst grp)(NestedPositivity.grpHoles hi grp))
    (length ds+c)=Some(EFVar(hi+j)ty).
Proof.
  intros names grp ds hi c bound members.
  destruct(NestedGroupSubstitution.find_exists(map fst grp)(nth c names NAnon)(members _ (nth_In names NAnon bound)))as[j found].
  pose proof(InductiveBlocks.findNameIdx_sound _ _ _ found)as row;rewrite nth_error_map in row.
  destruct(nth_error grp j)as[p|]eqn:selected;[|discriminate].
  exists j,(snd p);unfold nestKeyMap.
  assert(test:(length ds+c<?length ds)=false)by(apply Nat.ltb_ge;lia);rewrite test.
  replace(length ds+c-length ds)with c by lia.
  unfold NestedGroupSubstitution.reorder;rewrite nth_error_map,(@nth_error_nth' Name names c NAnon bound).
  cbn[option_map];unfold NestedGroupSubstitution.holeImage;rewrite found.
  rewrite(nth_error_nth _ _ (ESort LZero)(NestedGroupValuation.hole_at hi grp j p selected));reflexivity.
Qed.
End NestedResultSyntax.
Print Assumptions NestedResultSyntax.canonical_head.
Print Assumptions NestedResultSyntax.reordered_hole.
