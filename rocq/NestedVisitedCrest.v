(** Every selected constructor crest retains the actual inference and
    sort checks from the full positivity derivation. Determinism of the
    syntactic crest operation identifies it with any retained visit. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedConstructorWalk.
Import ListNotations.
Unset Implicit Arguments.
Module NestedVisitedCrest.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem checked:forall ops env ctx prog hi us ds names holes cs trees,
  PosD ops env ctx(ctors prog hi us ds names holes cs)trees->forall cv nf,
  In(cv,nf)cs->forall crest,
  nestCrest names us ds holes(instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest->
  Name_nodup(cv_lparams cv)=true /\exists ty u,opInfer ops env hi crest=ret ty /\opEnsureSort ops env hi ty=ret u.
Proof.
  intros ops env ctx prog hi us ds names holes cs trees run cv nf inside crest restored.
  destruct(NestedConstructorWalk.selected ops env ctx _ _ run cv nf inside)
    as[unique[crest'[ty[u[kinds[fields[res[visits[restore[inferred[sorted rest]]]]]]]]]]].
  rewrite restored in restore;inversion restore;subst crest'.
  split;[exact unique|exists ty,u;split;assumption].
Qed.
End NestedVisitedCrest.
Print Assumptions NestedVisitedCrest.checked.
