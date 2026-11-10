(** Canonical parameter substitution removes arbitrary input annotations.
    Its actual post-substitution range guard excludes every unresolved
    free variable, so hereditary frames follow from canonical parameters. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecCheck MajorPreparation SourceFrame.
Import ListNotations.
Unset Implicit Arguments.
Module CanonicalParameterFrames.
Import BlockInstallation BlockPositivity GeneratedRecursorCheck MajorPreparation SourceFrame.
Lemma annotations:forall e params d,Forall(Frame d)params->
  fvarRange(replaceFVars(nth_error params)e)<=length params->
  WScoped d(replaceFVars(nth_error params)e)/\LeavesBounded(replaceFVars(nth_error params)e).
Proof.
  induction e;intros params d hp hr;cbn[replaceFVars fvarRange]in *;
    try(solve[split;[reflexivity|intros leaf hl;cbn[fvarLeaves]in hl;contradiction]]).
  - destruct(nth_error params n)as[h|]eqn:hh;cbn[fvarRange]in hr.
    + pose proof(proj1(Forall_forall _ _)hp h(nth_error_In params n hh))as[hw[hb hl]];auto.
    + apply nth_error_None in hh;lia.
  - destruct(IHe1 params d hp ltac:(lia))as[ha hla];destruct(IHe2 params d hp ltac:(lia))as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 params d hp ltac:(lia))as[ha hla];destruct(IHe2 params d hp ltac:(lia))as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 params d hp ltac:(lia))as[ha hla];destruct(IHe2 params d hp ltac:(lia))as[hb hlb].
    split;[apply andb_true_iff;auto|intros leaf hl;apply in_app_iff in hl;destruct hl;auto].
  - destruct(IHe1 params d hp ltac:(lia))as[ha hla];destruct(IHe2 params d hp ltac:(lia))as[hb hlb];destruct(IHe3 params d hp ltac:(lia))as[hc hlc].
    split;[unfold WScoped;cbn[wscopedB];repeat rewrite andb_true_iff;repeat split;assumption|].
    intros leaf hl;cbn[fvarLeaves]in hl;repeat rewrite in_app_iff in hl;destruct hl as[hl|[hl|hl]];auto.
  - exact(IHe params d hp hr).
Qed.
Theorem frame:forall e params d,Forall(Frame d)params->
  fvarRange(targetCanonParams params e)<=length params->bvarBound(targetCanonParams params e)=0->
  Frame d(targetCanonParams params e).
Proof. intros e params d hp hr hb;destruct(annotations e params d hp hr)as[hw hl];split;[exact hw|auto]. Qed.
End CanonicalParameterFrames.
Print Assumptions CanonicalParameterFrames.frame.
