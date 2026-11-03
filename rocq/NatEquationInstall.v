(** Accepted structural certificates establish the actual equations of
    the extended model. Comparisons run before insertion, typing is derived
    from the installed pins, and substitution transports both readings. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel EnvExtend
  BlockInstall BlockPositivity MajorPreparation OpenTyping SourceFrame SourceContext
  SourceClaims SourceConstants SourceValues SourceServices SourceKnot CoreReduction
  CoreNative CoreLiterals LiteralSound EnvironmentGrowth GrowingReading
  NatOperationChecks NatOperationTyping NatEquationContext NatEquationTyping
  NatEquationFragment NatSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationInstall.
Import BlockInstallation BlockPositivity MajorPreparation OpenTyping SourceFrame
  SourceContext CoreReduction CoreNative NatOperationChecks NatEquationContext.
Lemma operation_not_nat : forall c, Name_mem c natOpNames=true -> Name_eqb c natName=false.
Proof.
  intros c hc; unfold natOpNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c; reflexivity.
Qed.
Section Installed.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Variable (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Let ops := checkerOps r.
Hypothesis checked_type : checkConstantVal ops env cv=ret tt.
Hypothesis checked_value : SourceValues.checkValue ops env cv value=ret tt.
Definition outEnv := mkEnv (CIDefn cv value hint::env_consts env) (env_tables env).
Definition outModel : EnvModel outEnv :=
  SourceValues.install_checked env m r calls cv value (CIDefn cv value hint) eq_refl
    (fun v h => ltac:(inversion h; reflexivity)) checked_type checked_value.
Lemma growth : EnvironmentGrowth.Grows env (em_cval m) outEnv (em_cval outModel).
Proof.
  change (EnvironmentGrowth.Grows env (em_cval m) outEnv
    (extend_cval (em_cval m) (cv_name cv) (SourceValues.valueReading env m value))).
  apply EnvironmentGrowth.grows_step; [constructor|].
  exact (proj1 (checkConstantVal_inv ops env cv checked_type)).
Qed.
Lemma sat_growth : forall phi g rho, Sat (em_cval m) env phi g rho ->
  Sat (em_cval outModel) outEnv phi g rho.
Proof.
  intros phi g; induction g as [|A g ih]; intros rho hs; [exact I|].
  destruct hs as [hs [hw [ht hm]]]; cbn [Sat]; split; [apply ih; exact hs|].
  destruct (GrowingReading.typed env (em_cval m) outEnv (em_cval outModel) growth phi A (shiftE 1 0 rho) hw) as [he hw'].
  rewrite he; exact (conj hw' (conj ht hm)).
Qed.
Lemma own_lookup : Env_find outEnv (cv_name cv)=Some (CIDefn cv value hint).
Proof. unfold outEnv,Env_find; cbn [env_consts find_const]; change (ci_name (CIDefn cv value hint)) with (cv_name cv); rewrite Name_eqb_refl; reflexivity. Qed.
Lemma before_nat_decl : Name_mem (cv_name cv) natOpNames=true ->
  checkStructural ops env outEnv (cv_name cv)=ret tt ->
  LiteralSound.MonoDecl env natName (ESort (LSucc LZero)).
Proof.
  intros hop hcheck; pose proof (proj1 (structural_pins ops env outEnv (cv_name cv) hop hcheck)) as h.
  unfold natOpGuard in h; apply andb_true_iff in h as [h _]; apply andb_true_iff in h as [hn _].
  destruct (LiteralSound.nat_guard outEnv hn) as [[ci [hf [hl ht]]] _].
  exists ci; split; [|auto].
  unfold outEnv,Env_find in hf; cbn [env_consts find_const] in hf.
  change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hf.
  rewrite (operation_not_nat (cv_name cv) hop) in hf; exact hf.
Qed.
Theorem equations : Name_mem (cv_name cv) natOpNames=true ->
  checkStructural ops env outEnv (cv_name cv)=ret tt -> forall phi rho,
  Sat (em_cval m) env phi gamma rho -> forall ab, In ab (natOpEquations 0 (cv_name cv)) ->
  interp (em_cval outModel) outEnv phi rho (readAt 2 (fst ab))=
  interp (em_cval outModel) outEnv phi rho (readAt 2 (snd ab)).
Proof.
  intros hop hcheck phi rho hs ab hi.
  destruct (structural_inv ops env outEnv (cv_name cv) hop hcheck) as [hg [hp [cv' [value' [hint' [hf heq]]]]]].
  rewrite own_lookup in hf; inversion hf; subst cv' value' hint'.
  pose proof (proj2 (structural_pins ops env outEnv (cv_name cv) hop hcheck)) as hself.
  unfold natOpStoredOk in hself; rewrite own_lookup in hself; apply andb_true_iff in hself as [hparams _].
  cbn [toConstantVal] in hparams.
  assert (no_params : cv_lparams cv=[]).
  { destruct (cv_lparams cv); [reflexivity|discriminate]. }
  pose proof (SourceValues.value_scope ops env cv value checked_value) as scope; rewrite no_params in scope.
  assert (hNat : LiteralSound.MonoDecl env natName (ESort (LSucc LZero))).
  { pose proof hg as h; unfold natOpGuard in h; apply andb_true_iff in h as [h _]; apply andb_true_iff in h as [hn _].
    destruct (LiteralSound.nat_guard outEnv hn) as [[ci [hfn [hl ht]]] _].
    exists ci; split; [|auto].
    unfold outEnv,Env_find in hfn; cbn [env_consts find_const] in hfn.
    change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hfn.
    rewrite (operation_not_nat (cv_name cv) hop) in hfn; exact hfn. }
  pose proof (NatEquationTyping.equations outEnv (cv_name cv) hop hg hp) as htyped.
  apply Forall_forall with (x:=ab) in htyped; [|exact hi].
  destruct htyped as [t [ha hb]].
  pose proof (sat_growth phi gamma rho hs) as hs'.
  destruct (@infer_sound V ST outEnv outModel phi gamma _ _ ha rho hs') as [hwa [_ [hT hma]]].
  destruct (@infer_sound V ST outEnv outModel phi gamma _ _ hb rho hs') as [hwb [_ [_ hmb]]].
  destruct (NatEquationFragment.equation_spec (cv_name cv) ab hi) as [[hsa [hfa hla]] [hsb [hfb hlb]]].
  apply Forall_forall with (x:=ab) in heq; [|exact hi].
  pose proof (SourceServices.defeq env m r calls phi 2 _ _ heq) as hd.
  assert (hfv : Frame 2 value) by (apply SourceConstants.closed_frame; [exact (proj1 (proj2 scope))|exact (proj2 (proj2 scope))]).
  assert (hv : WellDenoted (em_cval m) env phi rho value) by exact (proj1 (SourceValues.value_typed env m r calls cv value checked_type checked_value phi rho)).
  pose proof (NatSubstitution.reading env m cv value hint no_params scope (fst ab) hsa 2 phi rho) as hra.
  pose proof (NatSubstitution.reading env m cv value hint no_params scope (snd ab) hsb 2 phi rho) as hrb.
  change (interp (em_cval outModel) outEnv phi rho (readAt 2 (fst ab))=interp (em_cval m) env phi rho (readAt 2 (substConst0 (cv_name cv) value (fst ab)))) in hra.
  change (interp (em_cval outModel) outEnv phi rho (readAt 2 (snd ab))=interp (em_cval m) env phi rho (readAt 2 (substConst0 (cv_name cv) value (snd ab)))) in hrb.
  rewrite hra in hma; rewrite hrb in hmb; rewrite hra,hrb.
  eapply (NatEquationContext.equation env m phi hNat _ _ hd
    (NatSubstitution.frame (fst ab) 2 (cv_name cv) value hfv hfa)
    (NatSubstitution.frame (snd ab) 2 (cv_name cv) value hfv hfb)).
  - intros i ty hl; rewrite (NatSubstitution.leaves (fst ab) (cv_name cv) value (proj1 (proj2 scope))) in hl; exact (hla i ty hl).
  - intros i ty hl; rewrite (NatSubstitution.leaves (snd ab) (cv_name cv) value (proj1 (proj2 scope))) in hl; exact (hlb i ty hl).
  - exact hs.
  - exact hT.
  - exact (NatSubstitution.well_denoted env m cv value hint no_params scope (fst ab) hsa 2 phi rho hv hwa).
  - exact (NatSubstitution.well_denoted env m cv value hint no_params scope (snd ab) hsb 2 phi rho hv hwb).
  - exact hma.
  - exact hmb.
Qed.
Corollary equations_final : Name_mem (cv_name cv) natOpNames=true ->
  checkStructural ops env outEnv (cv_name cv)=ret tt -> forall phi rho,
  Sat (em_cval outModel) outEnv phi gamma rho -> forall ab, In ab (natOpEquations 0 (cv_name cv)) ->
  interp (em_cval outModel) outEnv phi rho (readAt 2 (fst ab))=
  interp (em_cval outModel) outEnv phi rho (readAt 2 (snd ab)).
Proof.
  intros hop hcheck phi rho hs ab hi; apply equations; try assumption.
  pose proof (before_nat_decl hop hcheck) as hn.
  destruct (NatEquationContext.sat_members outEnv outModel phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hn rho)) as hw.
  pose proof (proj1 (GrowingReading.typed env (em_cval m) outEnv (em_cval outModel) growth phi natTy rho hw)) as he.
  rewrite he in hy,hx; apply (NatEquationContext.members_sat env m phi hn rho); assumption.
Qed.
End Installed.
End NatEquationInstall.
Print Assumptions NatEquationInstall.equations.
Print Assumptions NatEquationInstall.equations_final.
