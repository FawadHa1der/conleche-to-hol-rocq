(** The actual constant validator supplies the closed-type semantic premise
    used by accepted inductive installation. Its inference and sort services
    remain explicit until the recursive core theorem supplies them. *)
From Stdlib Require Import Lists.List micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall
  BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame
  SourceContext SourceClaims SourceConstants SourceFull.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDeclaration.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts
  OpenTyping SourceFrame SourceContext.
Lemma checked_scope : forall ops env cv,
  checkConstantVal ops env cv=ret tt ->
  SourceConstants.ClosedWithParams (cv_lparams cv) (cv_type cv).
Proof.
  intros ops env cv h.
  destruct (checkConstantVal_inv ops env cv h) as [_ [_ [_ [hb [hf [hl rest]]]]]].
  apply bounded_spec in hb; unfold SourceConstants.ClosedWithParams; repeat split; auto; lia.
Qed.
Section Declaration.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (ops : CheckerOps).
Hypothesis infer_calls : forall phi e T, opInfer ops env 0 e=ret T -> SourceClaims.Full env m phi 0 e T.
Hypothesis sort_calls : forall phi T u, opEnsureSort ops env 0 T=ret u -> SourceClaims.Red env m phi 0 T (ESort u).
Theorem type_in_universe : forall cv,
  checkConstantVal ops env cv=ret tt ->
  exists u, forall phi rho,
    WellDenoted (em_cval m) env phi rho (cv_type cv) /\
    interp (em_cval m) env phi rho (cv_type cv) ∈ˢ typeU (Level_eval phi u).
Proof.
  intros cv h; destruct (checked_scope ops env cv h) as [hl [hf hb]].
  destruct (checkConstantVal_inv ops env cv h) as [_ [_ [_ [_ [_ [_ [_ [T [u [hi hu]]]]]]]]]].
  exists u; intros phi rho.
  pose proof (SourceConstants.closed_frame 0 (cv_type cv) hf hb) as hframe.
  pose proof (ctx_nil_leaves (em_cval m) env phi 0 [] (cv_type cv) eq_refl
    (SourceConstants.closed_leaves (cv_type cv) hf)) as [hc hg].
  assert (hs : Sat (em_cval m) env phi [] rho) by exact I.
  pose proof (SourceFull.type_in_sort env m phi 0 (cv_type cv) T u [] rho
    (infer_calls phi _ _ hi) (sort_calls phi _ _ hu) hframe hc hs (hg rho hs)) as ht.
  unfold readAt in ht; rewrite closeN_of_no_fvar in ht by exact hf; exact ht.
Qed.
Theorem closed_type_sound : forall cv,
  checkConstantVal ops env cv=ret tt -> forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type cv) /\
  IsTy (interp (em_cval m) env phi rho (cv_type cv)).
Proof.
  intros cv hc phi rho; destruct (type_in_universe cv hc) as [u hu].
  destruct (hu phi rho) as [hw hm]; split; [exact hw|exact (IsTy_of_mem_typeU hm)].
Qed.
End Declaration.
End SourceDeclaration.
Print Assumptions SourceDeclaration.checked_scope.
Print Assumptions SourceDeclaration.closed_type_sound.
