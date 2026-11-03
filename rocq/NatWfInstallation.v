(** Transport of actual checked WF certificates through definition insertion.
    The old proof is realized in its exact hypothesis context; the result
    is a member of the installed characteristic equation. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel EnvExtend BlockInstall
  BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext SourceConstants SourceClaims
  SourceKnot SourceValues SourceCheckedTerm CoreReduction LiteralSound NatOperationChecks NatSubstitution
  NatEquationContext NatEquationInstall NatWfChecks NatWfSubstitution NatWfContext NatWfApplied NatWfTyping.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfInstallation.
Import BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext CoreReduction
  NatOperationChecks NatEquationContext NatWfChecks NatWfContext.
Section Installed.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Variable (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Let ops := checkerOps r.
Hypothesis checked_type : checkConstantVal ops env cv=ret tt.
Hypothesis checked_value : SourceValues.checkValue ops env cv value=ret tt.
Hypothesis no_params : cv_lparams cv=[].
Let outEnv := NatEquationInstall.outEnv env cv value hint.
Let outModel := NatEquationInstall.outModel env m r calls cv value hint checked_type checked_value.
Let subst := substConst0 (cv_name cv) value.
Lemma scope : SourceConstants.ClosedWithParams [] value.
Proof. pose proof (SourceValues.value_scope ops env cv value checked_value) as h; rewrite no_params in h; exact h. Qed.
Lemma reading : forall e, NatWfSubstitution.fragment (cv_name cv) e=true -> forall d phi rho,
  interp (em_cval outModel) outEnv phi rho (readAt d e)=
  interp (em_cval m) env phi rho (readAt d (subst e)).
Proof. intros e h d phi rho; exact (NatWfSubstitution.reading env m cv value hint no_params scope e h d phi rho). Qed.
Lemma grade_transport : forall e, NatWfSubstitution.fragment (cv_name cv) e=true -> forall d phi rho,
  GradedTy (em_cval outModel) outEnv phi rho (readAt d e) ->
  GradedTy (em_cval m) env phi rho (readAt d (subst e)).
Proof.
  intros e hf d phi rho [hw ht]; split.
  - apply (NatWfSubstitution.well_denoted env m cv value hint no_params scope e hf d phi rho); [|exact hw].
    exact (proj1 (SourceValues.value_typed env m r calls cv value checked_type checked_value phi rho)).
  - rewrite <-(reading e hf d phi rho); exact ht.
Qed.
Lemma inferred_grade : forall phi g rho e u,
  Sat (em_cval outModel) outEnv phi g rho -> Infer outEnv g e (ESort u) ->
  GradedTy (em_cval outModel) outEnv phi rho e.
Proof.
  intros phi g rho e u hs hi; destruct (@infer_sound V ST outEnv outModel phi g e (ESort u) hi rho hs) as [hw [_ [_ hm]]].
  split; [exact hw|exact (IsTy_of_mem_typeU hm)].
Qed.
Theorem realize_context : forall phi h1 h2 target applied inferred rho v1 v2,
  SourceClaims.Full env m phi 4 applied inferred -> SourceClaims.DefEq env m phi 4 inferred (subst target) ->
  Frame 2 h1 -> Frame 2 h2 -> Frame 2 target -> NatLeaves target ->
  NatWfSubstitution.fragment (cv_name cv) h1=true ->
  NatWfSubstitution.fragment (cv_name cv) h2=true ->
  NatWfSubstitution.fragment (cv_name cv) target=true ->
  Frame 4 applied -> Allowed (subst h1) (subst h2) applied ->
  Sat (em_cval m) env phi gamma rho ->
  GradedTy (em_cval outModel) outEnv phi rho (readAt 2 h1) ->
  GradedTy (em_cval outModel) outEnv phi rho (readAt 2 h2) ->
  v1 ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 h1) ->
  v2 ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 h2) ->
  Infer outEnv (gamma4 h1 h2) (readAt 4 target) (ESort LZero) ->
  LiteralSound.MonoDecl env natName (ESort (LSucc LZero)) ->
  exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 target).
Proof.
  intros phi h1 h2 target applied inferred rho v1 v2 hi he hf1 hf2 hft hlt hfrag1 hfrag2 hfragt hfa haa hs hg1 hg2 hm1 hm2 htarget hn.
  pose proof (NatEquationInstall.sat_growth env m r calls cv value hint checked_type checked_value phi gamma rho hs) as hsout.
  pose proof (NatWfContext.sat outEnv outModel phi h1 h2 rho v1 v2 hf2 hsout hg1 hg2 hm1 hm2) as hs4out.
  assert (hfv : Frame 2 value) by (apply SourceConstants.closed_frame; [exact (proj1 (proj2 scope))|exact (proj2 (proj2 scope))]).
  pose proof (NatSubstitution.frame h1 2 (cv_name cv) value hfv hf1) as hfs1.
  pose proof (NatSubstitution.frame h2 2 (cv_name cv) value hfv hf2) as hfs2.
  pose proof (NatSubstitution.frame target 2 (cv_name cv) value hfv hft) as hfst.
  pose proof (grade_transport h1 hfrag1 2 phi rho hg1) as hgs1.
  pose proof (grade_transport h2 hfrag2 2 phi rho hg2) as hgs2.
  pose proof hm1 as hms1; rewrite (reading h1 hfrag1 2 phi rho) in hms1.
  pose proof hm2 as hms2; rewrite (reading h2 hfrag2 2 phi rho) in hms2.
  pose proof (NatWfContext.sat env m phi (subst h1) (subst h2) rho v1 v2 hfs2 hs hgs1 hgs2 hms1 hms2) as hs4.
  pose proof (NatWfContext.grades env m phi (subst h1) (subst h2) rho v1 v2 hfs1 hfs2 hgs1 hgs2) as [hgs14 hgs24].
  assert (hfst4 : Frame 4 (subst target)) by exact (frame_mono _ 2 4 ltac:(lia) hfst).
  assert (hat : Allowed (subst h1) (subst h2) (subst target)).
  { apply nat_allowed; unfold NatLeaves,subst; rewrite NatSubstitution.leaves by exact (proj1 (proj2 scope)); exact hlt. }
  pose proof (SourceCheckedTerm.claims env m phi 4 applied inferred (subst target) hi he hfa hfst4
    (gamma4 (subst h1) (subst h2)) (push v2 (push v1 rho))
    (NatWfContext.context env m phi _ _ _ hfa haa)
    (NatWfContext.context env m phi _ _ _ hfst4 hat) hs4
    (NatWfContext.grading env m phi hn _ _ _ _ haa hgs14 hgs24)
    (NatWfContext.grading env m phi hn _ _ _ _ hat hgs14 hgs24)
    (grade_transport target hfragt 4 phi _ (inferred_grade phi _ _ _ LZero hs4out htarget))) as [hw hm].
  rewrite <-(reading target hfragt 4 phi (push v2 (push v1 rho))) in hm.
  pose proof (NatWfContext.reading_push outEnv outModel phi 3 target (push v1 rho) v2
    (frame_mono target 2 3 ltac:(lia) hft)) as hr1.
  pose proof (NatWfContext.reading_push outEnv outModel phi 2 target rho v1 hft) as hr2.
  exists (interp (em_cval m) env phi (push v2 (push v1 rho)) (readAt 4 applied)).
  exact (eq_ind _ (fun T=>interp (em_cval m) env phi (push v2 (push v1 rho)) (readAt 4 applied) ∈ˢ T) hm _ (eq_trans hr1 hr2)).
Qed.
End Installed.
End NatWfInstallation.
Print Assumptions NatWfInstallation.realize_context.
