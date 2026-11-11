(** The actual class matcher is invariant under annotation erasure on
    the recorded parameter side. Its range guards guarantee every free
    variable is canonicalized before any inference/defeq callback. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  CallSubstitutionSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module ClassMatchErasure.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck CallSubstitutionSyntax.
Lemma bound:forall e,bvarBound(eraseFVarTys e)=bvarBound e.
Proof. induction e;unfold eraseFVarTys in *;cbn[replaceFVars bvarBound];congruence. Qed.
Lemma canonical:forall e pfvs,fvarRange e<=length pfvs->
  targetCanonParams pfvs(eraseFVarTys e)=targetCanonParams pfvs e.
Proof.
  induction e;intros pfvs range;cbn[fvarRange]in range;
    unfold targetCanonParams,eraseFVarTys in *;cbn[replaceFVars];try reflexivity.
  - destruct(nth_error pfvs n)as[v|]eqn:selected;[reflexivity|apply nth_error_None in selected;lia].
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2 by lia;reflexivity.
  - rewrite IHe1,IHe2,IHe3 by lia;reflexivity.
  - rewrite IHe by lia;reflexivity.
Qed.
Lemma equal_bounds:forall a b,ErasedEq a b->bvarBound a=bvarBound b /\fvarRange a=fvarRange b.
Proof. intros a b equal;unfold ErasedEq in equal;split;[rewrite <-(bound a),<-(bound b),equal|rewrite <-(erased_range a),<-(erased_range b),equal];reflexivity. Qed.
Lemma equal_canonical:forall a b,ErasedEq a b->forall pfvs,fvarRange a<=length pfvs->
  targetCanonParams pfvs a=targetCanonParams pfvs b.
Proof.
  intros a b equal pfvs range;pose proof(proj2(equal_bounds a b equal))as same.
  rewrite <-(canonical a pfvs range),<-(canonical b pfvs ltac:(lia));unfold ErasedEq in equal;rewrite equal;reflexivity.
Qed.
Theorem parameters:forall ops env d absM pfvs ys zs,Forall2 ErasedEq ys zs->forall xs,
  targetParamsDefEq ops env d absM pfvs xs ys=targetParamsDefEq ops env d absM pfvs xs zs.
Proof.
  intros ops env d absM pfvs ys zs equal;induction equal;intros[|a xs];try reflexivity.
  cbn[targetParamsDefEq];destruct(equal_bounds x y H)as[closed range];rewrite <-closed,<-range.
  destruct((bvarBound a=?0)&&(bvarBound x=?0)&&(fvarRange a<=?length pfvs)&&(fvarRange x<=?length pfvs))eqn:guarded;[|reflexivity].
  apply andb_true_iff in guarded as[_ rg];apply Nat.leb_le in rg.
  rewrite(equal_canonical x y H pfvs rg),IHequal;reflexivity.
Qed.
Theorem checked:forall ops env p tys pfvs us ds lvls ys zs,Forall2 ErasedEq ys zs->
  targetClassMatch ops env p tys pfvs us ds lvls ys=targetClassMatch ops env p tys pfvs us ds lvls zs.
Proof.
  intros;unfold targetClassMatch;destruct(UniverseCompare.isEquivList us lvls)as[[|]|];try reflexivity;apply parameters;assumption.
Qed.
End ClassMatchErasure.
Print Assumptions ClassMatchErasure.checked.
