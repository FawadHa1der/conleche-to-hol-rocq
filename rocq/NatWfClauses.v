(** One- and two-hypothesis characteristic clauses derived from actual
    checked certificate claims, with all application/context premises built. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext SourceConstants SourceClaims
  SourceKnot SourceValues CoreReduction LiteralSound NatOperationChecks NatSubstitution NatEquationContext
  NatEquationInstall NatWfChecks NatWfSubstitution NatWfContext NatWfApplied NatWfTyping NatWfCertificate NatWfInstallation.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfClauses.
Import BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext CoreReduction
  NatOperationChecks NatEquationContext NatWfChecks NatWfContext.
Lemma constant_fragment : forall c n, NatWfSubstitution.fragment c (EConst n [])=true.
Proof. intros; cbn [NatWfSubstitution.fragment]; destruct (Name_eqb n c); reflexivity. Qed.
Section Clauses.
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
Hypothesis old_nat : LiteralSound.MonoDecl env natName (ESort (LSucc LZero)).
Hypothesis new_nat : LiteralSound.MonoDecl outEnv natName (ESort (LSucc LZero)).
Let scope := NatWfInstallation.scope env r cv value checked_value no_params.
Lemma substituted_frame : forall e, Frame 2 e -> Frame 2 (subst e).
Proof.
  intros e hf; apply NatSubstitution.frame; [apply SourceConstants.closed_frame; [exact (proj1 (proj2 scope))|exact (proj2 (proj2 scope))]|exact hf].
Qed.
Lemma substituted_leaves : forall e, NatLeaves e -> NatLeaves (subst e).
Proof. intros e hl; unfold NatLeaves,subst; rewrite NatSubstitution.leaves by exact (proj1 (proj2 scope)); exact hl. Qed.
Theorem one : forall phi h1 target proof,
  NatWfCertificate.Claims env m phi (cv_name cv) value ([h1],target) proof ->
  Frame 2 h1 -> NatLeaves h1 -> NatWfSubstitution.fragment (cv_name cv) h1=true ->
  Frame 2 target -> NatLeaves target -> NatWfSubstitution.fragment (cv_name cv) target=true ->
  Infer outEnv gamma (readAt 2 h1) (ESort LZero) ->
  Infer outEnv (gamma4 h1 natTy) (readAt 4 target) (ESort LZero) ->
  forall rho, Sat (em_cval m) env phi gamma rho ->
  (exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 h1)) ->
  exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 target).
Proof.
  intros phi h1 target proof [hg [T [hi he]]] hf1 hl1 hfrag1 hft hlt hfragt htype1 htypet rho hs [v1 hm1].
  pose proof (NatWfCertificate.proof_scope env (cv_name cv) value [h1] target proof hg) as [_ [hpf hpb]].
  pose proof (NatWfApplied.one (substConstAll (cv_name cv) value proof) (subst h1) (subst natTy)
    hpf hpb (substituted_frame h1 hf1) (substituted_leaves h1 hl1)) as [hfa haa].
  pose proof (NatEquationInstall.sat_growth env m r calls cv value hint checked_type checked_value phi gamma rho hs) as hsout.
  eapply (NatWfInstallation.realize_context env m r calls cv value hint checked_type checked_value no_params phi
    h1 natTy target _ T rho v1 (rho 0) hi he hf1 (NatWfApplied.nat_frame 2) hft hlt hfrag1
    (constant_fragment (cv_name cv) natName) hfragt hfa haa hs).
  - exact (NatWfInstallation.inferred_grade env m r calls cv value hint checked_type checked_value phi gamma rho _ LZero hsout htype1).
  - exact (NatEquationContext.nat_grade outEnv outModel phi new_nat rho).
  - exact hm1.
  - exact (proj1 (NatEquationContext.sat_members outEnv outModel phi rho hsout)).
  - exact htypet.
  - exact old_nat.
Qed.
Theorem two : forall phi h1 h2 target proof,
  NatWfCertificate.Claims env m phi (cv_name cv) value ([h1;h2],target) proof ->
  Frame 2 h1 -> NatLeaves h1 -> NatWfSubstitution.fragment (cv_name cv) h1=true ->
  Frame 2 h2 -> NatLeaves h2 -> NatWfSubstitution.fragment (cv_name cv) h2=true ->
  Frame 2 target -> NatLeaves target -> NatWfSubstitution.fragment (cv_name cv) target=true ->
  Infer outEnv gamma (readAt 2 h1) (ESort LZero) ->
  Infer outEnv gamma (readAt 2 h2) (ESort LZero) ->
  Infer outEnv (gamma4 h1 h2) (readAt 4 target) (ESort LZero) ->
  forall rho, Sat (em_cval m) env phi gamma rho ->
  (exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 h1)) ->
  (exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 h2)) ->
  exists witness, witness ∈ˢ interp (em_cval outModel) outEnv phi rho (readAt 2 target).
Proof.
  intros phi h1 h2 target proof [hg [T [hi he]]] hf1 hl1 hfrag1 hf2 hl2 hfrag2 hft hlt hfragt htype1 htype2 htypet rho hs [v1 hm1] [v2 hm2].
  pose proof (NatWfCertificate.proof_scope env (cv_name cv) value [h1;h2] target proof hg) as [_ [hpf hpb]].
  pose proof (NatWfApplied.two (substConstAll (cv_name cv) value proof) (subst h1) (subst h2)
    hpf hpb (substituted_frame h1 hf1) (substituted_leaves h1 hl1) (substituted_frame h2 hf2) (substituted_leaves h2 hl2)) as [hfa haa].
  pose proof (NatEquationInstall.sat_growth env m r calls cv value hint checked_type checked_value phi gamma rho hs) as hsout.
  eapply (NatWfInstallation.realize_context env m r calls cv value hint checked_type checked_value no_params phi
    h1 h2 target _ T rho v1 v2 hi he hf1 hf2 hft hlt hfrag1 hfrag2 hfragt hfa haa hs).
  - exact (NatWfInstallation.inferred_grade env m r calls cv value hint checked_type checked_value phi gamma rho _ LZero hsout htype1).
  - exact (NatWfInstallation.inferred_grade env m r calls cv value hint checked_type checked_value phi gamma rho _ LZero hsout htype2).
  - exact hm1.
  - exact hm2.
  - exact htypet.
  - exact old_nat.
Qed.
End Clauses.
End NatWfClauses.
Print Assumptions NatWfClauses.one.
Print Assumptions NatWfClauses.two.
