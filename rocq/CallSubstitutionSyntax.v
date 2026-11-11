(** The exact parallel free-variable substitution used by TargetCallTie:
    variables below the walk cut are substituted, later variables are
    shifted to the rule cut. Equality here erases only fvar annotations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module CallSubstitutionSyntax.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck RestoredTelescopeSyntax.
Definition ErasedEq a b:=eraseFVarTys a=eraseFVarTys b.
Definition NotPi e:=forall a b,e<>EForall a b.
Fixpoint substFvars b D(s:nat->Expr)e:=match e with
  |EFVar i ty=>if i<?b then s i else EFVar(i-b+D)(substFvars b D s ty)
  |EApp f a=>EApp(substFvars b D s f)(substFvars b D s a)
  |ELam a t=>ELam(substFvars b D s a)(substFvars b D s t)
  |EForall a t=>EForall(substFvars b D s a)(substFvars b D s t)
  |ELet a v t=>ELet(substFvars b D s a)(substFvars b D s v)(substFvars b D s t)
  |EProj n i t=>EProj n i(substFvars b D s t)|_=>e end.
Definition callSubst ctx prog fvs v:=if v<?ctxNumParams ctx then EFVar v(ESort LZero)
  else if v<?hiAt ctx(length prog)then
    match nestHoleImg ctx prog v with Some e=>e|None=>defaultExpr end
  else nth(v-hiAt ctx(length prog))fvs defaultExpr.
Lemma hole_below_parameters:forall ctx i,i<ctxNumParams ctx->forall prog,nestHoleImg ctx prog i=None.
Proof.
  intros ctx i bound prog;induction prog as[|h prog IH];cbn[nestHoleImg].
  - assert((ctxNumParams ctx<=?i)=false)by(apply Nat.leb_gt;lia);rewrite H;reflexivity.
  - assert((i=?hiAt ctx(length prog))=false)by(apply Nat.eqb_neq;unfold hiAt;lia);rewrite H;exact IH.
Qed.
Lemma hole_present:forall ctx prog i,ctxNumParams ctx<=i->i<hiAt ctx(length prog)->
  exists e,nestHoleImg ctx prog i=Some e.
Proof.
  intros ctx prog;induction prog as[|h prog IH];intros i low high;cbn[nestHoleImg].
  - assert((ctxNumParams ctx<=?i)=true)by(apply Nat.leb_le;exact low).
    assert((i<?hiAt ctx 0)=true)by(apply Nat.ltb_lt;exact high);rewrite H,H0;eexists;reflexivity.
  - destruct(i=?hiAt ctx(length prog))eqn:equal;[eexists;reflexivity|].
    apply Nat.eqb_neq in equal;apply IH;[exact low|unfold hiAt in *;cbn[length]in high;lia].
Qed.
Lemma imagesAfter_below:forall xs f d i,i<d->imagesAfter f d xs i=f i.
Proof.
  induction xs as[|x xs IH];intros f d i low;[reflexivity|].
  cbn[imagesAfter];rewrite IH by lia;unfold update.
  assert((i=?d)=false)by(apply Nat.eqb_neq;lia);rewrite H;reflexivity.
Qed.
Lemma erased_refl:forall e,ErasedEq e e.
Proof. intros;reflexivity. Qed.
Lemma erased_sym:forall a b,ErasedEq a b->ErasedEq b a.
Proof. intros a b h;symmetry;exact h. Qed.
Lemma erased_trans:forall a b c,ErasedEq a b->ErasedEq b c->ErasedEq a c.
Proof. intros a b c h h';exact(eq_trans h h'). Qed.
Lemma erased_notPi:forall x y,ErasedEq x y->NotPi y->NotPi x.
Proof. intros x y equal noPi a b ->;destruct y;try discriminate;exfalso;apply(noPi y1 y2);reflexivity. Qed.
Lemma erased_range:forall e,fvarRange(eraseFVarTys e)=fvarRange e.
Proof. induction e;unfold eraseFVarTys in *;cbn[replaceFVars fvarRange];congruence. Qed.
Lemma erased_occ:forall e names lo hi,nestOcc names lo hi(eraseFVarTys e)=nestOcc names lo hi e.
Proof. induction e;intros;unfold eraseFVarTys in *;cbn[replaceFVars nestOcc];congruence. Qed.
Lemma erased_pis:forall ds e,eraseFVarTys(InductiveBlocks.mkPis ds e)=
  InductiveBlocks.mkPis(map eraseFVarTys ds)(eraseFVarTys e).
Proof. induction ds;intro;[reflexivity|unfold eraseFVarTys in *;cbn[InductiveBlocks.mkPis map replaceFVars];rewrite IHds;reflexivity]. Qed.
Lemma subst_pis:forall ds e b D s,substFvars b D s(InductiveBlocks.mkPis ds e)=
  InductiveBlocks.mkPis(map(substFvars b D s)ds)(substFvars b D s e).
Proof. induction ds;intros;cbn[InductiveBlocks.mkPis map substFvars];[reflexivity|rewrite IHds;reflexivity]. Qed.
Lemma subst_apps:forall xs f b D s,substFvars b D s(mkAppN f xs)=
  mkAppN(substFvars b D s f)(map(substFvars b D s)xs).
Proof. induction xs;intros;[reflexivity|cbn[mkAppN map];rewrite IHxs;reflexivity]. Qed.
Lemma subst_notPi:forall b D s,(forall i,i<b->NotPi(s i))->forall e,NotPi e->NotPi(substFvars b D s e).
Proof.
  intros b D s image e noPi a t equal;destruct e;cbn[substFvars]in equal;try discriminate.
  - destruct(n<?b)eqn:low;[apply Nat.ltb_lt in low;exact(image n low a t equal)|discriminate].
  - exact(noPi e1 e2 eq_refl).
Qed.
Theorem replace_subst:forall f b D s,
  (forall i ty,i<b->ErasedEq(replaceFVars f(EFVar i ty))(s i))->
  forall e,fvarRange e<=b->ErasedEq(replaceFVars f e)(substFvars b D s e).
Proof.
  intros f b D s images e;induction e;intro range;cbn[fvarRange]in range;
    unfold ErasedEq,eraseFVarTys in *;cbn[replaceFVars substFvars];try reflexivity.
  - assert((n<?b)=true)by(apply Nat.ltb_lt;lia);rewrite H;apply images;lia.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by lia;reflexivity.
Qed.
Lemma imagesAfter_at:forall xs f d j,j<length xs->imagesAfter f d xs(d+j)=nth_error xs j.
Proof.
  induction xs as[|x xs IH];intros f d j bound;[cbn[length]in bound;lia|].
  destruct j as[|j].
  - cbn[imagesAfter nth_error];rewrite Nat.add_0_r,imagesAfter_below by lia;unfold update;rewrite Nat.eqb_refl;reflexivity.
  - cbn[imagesAfter nth_error];replace(d+S j)with(S d+j)by lia;apply IH;cbn[length]in bound;lia.
Qed.
Lemma imagesAfter_above:forall xs f d i,d+length xs<=i->imagesAfter f d xs i=f i.
Proof.
  induction xs as[|x xs IH];intros f d i high;[reflexivity|].
  cbn[imagesAfter];rewrite IH by(cbn[length]in high;lia);unfold update.
  assert((i=?d)=false)by(apply Nat.eqb_neq;cbn[length]in high;lia);rewrite H;reflexivity.
Qed.
Theorem dom_substitution:forall ctx prog fvs i D,i<=length fvs->forall nd,
  fvarRange nd<=hiAt ctx(length prog)+i->
  ErasedEq(replaceFVars(imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))nd)
    (substFvars(hiAt ctx(length prog)+i)D(callSubst ctx prog fvs)nd).
Proof.
  intros ctx prog fvs i D count nd range;apply replace_subst;[|exact range].
  intros v ty bound;unfold callSubst.
  destruct(v<?ctxNumParams ctx)eqn:parameter.
  - apply Nat.ltb_lt in parameter;cbn[replaceFVars];rewrite imagesAfter_below by(unfold hiAt;lia).
    rewrite hole_below_parameters by exact parameter;reflexivity.
  - apply Nat.ltb_ge in parameter;destruct(v<?hiAt ctx(length prog))eqn:hole.
    + apply Nat.ltb_lt in hole;cbn[replaceFVars];rewrite imagesAfter_below by exact hole.
      destruct(hole_present ctx prog v parameter hole)as[e image];rewrite image;reflexivity.
    + apply Nat.ltb_ge in hole;cbn[replaceFVars].
      replace v with(hiAt ctx(length prog)+(v-hiAt ctx(length prog)))at 1 by lia.
      rewrite imagesAfter_at by(rewrite firstn_length,Nat.min_l by exact count;lia).
      rewrite nth_error_firstn;assert((v-hiAt ctx(length prog)<?i)=true)by(apply Nat.ltb_lt;lia);rewrite H.
      assert(inside:v-hiAt ctx(length prog)<length fvs)by lia.
      destruct(nth_error fvs(v-hiAt ctx(length prog)))as[e|]eqn:selected.
      * rewrite(nth_error_nth _ _ defaultExpr selected);reflexivity.
      * apply nth_error_None in selected;lia.
Qed.
End CallSubstitutionSyntax.
Print Assumptions CallSubstitutionSyntax.dom_substitution.
