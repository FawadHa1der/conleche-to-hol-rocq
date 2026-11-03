(** Exact value-checking stages of Kernel/Checker.lean. The source knot
    supplies the semantic services; successful values construct model
    extensions, including opaque/theorem witnesses that are not stored. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend EnvironmentGrowth
  BlockParts BlockInstall BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping
  SourceFrame SourceContext SourceConstants SourceClaims SourceDeclaration SourceServices
  SourceKnot CoreLiteralGuards CoreLiterals CoreReduction LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceValues.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Definition hasStrLit := CoreLiteralGuards.hasStrLit.
Definition unresolvedKind := unresolvedConstsKind.
Definition checkValue ops env cv value : Result unit :=
  guard (looseBVarsBounded 0 value) Invalid LooseVariable ;;
  guard (negb (hasFvar value)) Invalid FreeVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) value) Invalid UndeclaredLevel ;;
  guard (constsResolve env value) (unresolvedKind env value) UnresolvedConstant ;;
  T <- opInfer ops env 0 value ;;
  eq <- opDefEq ops env 0 T (cv_type cv) ;;
  guard eq Invalid CoreReductionUnsupported.
Definition checkDefnVal ops env cv value hint : Result Env :=
  checkValue ops env cv value ;; ret (mkEnv (CIDefn cv value hint::env_consts env) (env_tables env)).
Definition checkOpaqueVal ops env cv value : Result Env :=
  checkValue ops env cv value ;; ret (mkEnv (CIAxiom cv::env_consts env) (env_tables env)).
Definition checkThmVal ops env cv value : Result Env :=
  st <- opInfer ops env 0 (cv_type cv) ;;
  u <- opEnsureSort ops env 0 st ;;
  ok <- liftFueled UniverseMismatch (UniverseCompare.isEquiv u LZero) ;;
  guard ok Invalid UniverseMismatch ;;
  checkValue ops env cv value ;;
  ret (mkEnv (CIThm cv::env_consts env) (env_tables env)).
Theorem value_inv : forall ops env cv value,
  checkValue ops env cv value=ret tt ->
  looseBVarsBounded 0 value=true /\ hasFvar value=false /\
  allLevelParamsDefined (cv_lparams cv) value=true /\ constsResolve env value=true /\
  exists T, opInfer ops env 0 value=ret T /\ opDefEq ops env 0 T (cv_type cv)=ret true.
Proof.
  intros ops env cv value h; unfold checkValue in h.
  apply bind_ok in h as [u1 [h1 h]]; apply bind_ok in h as [u2 [h2 h]].
  apply bind_ok in h as [u3 [h3 h]]; apply bind_ok in h as [u4 [h4 h]].
  apply bind_ok in h as [T [hT h]]; apply bind_ok in h as [eq [he h]].
  apply guard_ok in h1 as [h1 _]; apply guard_ok in h2 as [h2 _].
  apply guard_ok in h3 as [h3 _]; apply guard_ok in h4 as [h4 _].
  apply guard_ok in h as [h _]; subst eq; apply negb_true_iff in h2.
  repeat split; auto; exists T; auto.
Qed.
Lemma value_scope : forall ops env cv value, checkValue ops env cv value=ret tt ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Proof.
  intros ops env cv value h; destruct (value_inv ops env cv value h) as [hb [hf [hl rest]]].
  unfold SourceConstants.ClosedWithParams; apply bounded_spec in hb; repeat split; auto; lia.
Qed.
Lemma defn_run : forall ops env cv value hint env', checkDefnVal ops env cv value hint=ret env' ->
  checkValue ops env cv value=ret tt /\ env'=mkEnv (CIDefn cv value hint::env_consts env) (env_tables env).
Proof.
  intros ops env cv value hint env' h; unfold checkDefnVal in h; apply bind_ok in h as [[] [hv h]]; inversion h; auto.
Qed.
Lemma opaque_run : forall ops env cv value env', checkOpaqueVal ops env cv value=ret env' ->
  checkValue ops env cv value=ret tt /\ env'=mkEnv (CIAxiom cv::env_consts env) (env_tables env).
Proof.
  intros ops env cv value env' h; unfold checkOpaqueVal in h; apply bind_ok in h as [[] [hv h]]; inversion h; auto.
Qed.
Lemma theorem_run : forall ops env cv value env', checkThmVal ops env cv value=ret env' ->
  checkValue ops env cv value=ret tt /\ env'=mkEnv (CIThm cv::env_consts env) (env_tables env) /\
  exists st u, opInfer ops env 0 (cv_type cv)=ret st /\ opEnsureSort ops env 0 st=ret u /\
    UniverseCompare.isEquiv u LZero=Some true.
Proof.
  intros ops env cv value env' h; unfold checkThmVal in h.
  apply bind_ok in h as [st [hi h]]; apply bind_ok in h as [u [hs h]].
  apply bind_ok in h as [ok [hu h]]; apply bind_ok in h as [[] [hg h]].
  apply guard_ok in hg as [hg _]; subst ok; unfold liftFueled in hu; apply unwrap_ok in hu.
  apply bind_ok in h as [[] [hv h]]; inversion h; subst env'; split; [exact hv|split; [reflexivity|]].
  exists st,u; auto.
Qed.
Lemma closed_context : forall {V} `{ST : SetTheory V} cval env phi e,
  hasFvar e=false -> CtxOk cval env phi 0 [] e.
Proof. intros; apply ctx_nil_leaves; [reflexivity|apply SourceConstants.closed_leaves; assumption]. Qed.
Section Values.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (r : CoreReduction.Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Let ops := CoreReduction.checkerOps r.
Theorem value_typed : forall cv value,
  checkConstantVal ops env cv=ret tt -> checkValue ops env cv value=ret tt ->
  forall phi rho,
  WellDenoted (em_cval m) env phi rho value /\
  interp (em_cval m) env phi rho value ∈ˢ interp (em_cval m) env phi rho (cv_type cv).
Proof.
  intros cv value hcv hv phi rho.
  destruct (value_inv ops env cv value hv) as [hb [hf [hl [hc [T [hi he]]]]]].
  destruct (SourceDeclaration.checked_scope ops env cv hcv) as [hpt [hct hbt]].
  assert (hfv : Frame 0 value) by (apply SourceConstants.closed_frame; [exact hf|apply bounded_spec in hb; lia]).
  pose proof (SourceConstants.closed_frame 0 (cv_type cv) hct hbt) as hfc.
  destruct (closed_context (em_cval m) env phi value hf) as [hcvx hgv].
  destruct (closed_context (em_cval m) env phi (cv_type cv) hct) as [hcc hgc].
  assert (hs : Sat (em_cval m) env phi [] rho) by exact I.
  destruct (SourceServices.infer env m r calls phi 0 value T hi hfv) as [hft [hsub hsem]].
  destruct (hsem [] rho hcvx hs (hgv rho hs)) as [hwv [[hwT hTT] hm]].
  destruct (SourceServices.checked_type env m r calls cv hcv phi rho) as [hwc hTc].
  assert (hrt : readAt 0 (cv_type cv)=cv_type cv) by (unfold readAt; apply closeN_of_no_fvar; exact hct).
  pose proof (SourceServices.defeq env m r calls phi 0 T (cv_type cv) he [] rho hft hfc
    (ctx_sub (em_cval m) env phi 0 [] value T hsub hcvx) hcc hs
    (leaves_gr_sub (em_cval m) env phi 0 value T rho hsub (hgv rho hs)) (hgc rho hs)) as hde.
  rewrite hrt in hde; specialize (hde hwT hwc (IsTy_ne_pt hTT) (IsTy_ne_pt hTc)).
  rewrite hde in hm; unfold readAt in hwv,hm; rewrite closeN_of_no_fvar in hwv,hm by exact hf; auto.
Qed.
Definition valueReading value phi := interp (em_cval m) env phi (fun _ => empty) value.
Definition install_checked : forall cv value ci,
  toConstantVal ci=cv -> (forall v, const_value ci=Some v -> v=value) ->
  checkConstantVal ops env cv=ret tt -> checkValue ops env cv value=ret tt ->
  EnvModel (mkEnv (ci::env_consts env) (env_tables env)).
Proof.
  intros cv value ci hci hcval hcv hv.
  pose proof (proj1 (checkConstantVal_inv ops env cv hcv)) as hfresh.
  pose proof (proj1 (proj2 (checkConstantVal_inv ops env cv hcv))) as hunres.
  pose proof (proj1 (value_inv ops env cv value hv)) as hbound.
  assert (hname : ci_name ci=cv_name cv) by (rewrite <-hci; destruct ci; reflexivity).
  apply (extend_EnvModel_general env m ci (valueReading value)).
  - rewrite hname; exact hfresh.
  - intros phi psi hp; unfold valueReading; apply interp_phi_congr; [exact (@em_cval_congr V ST env m)|exact hp].
  - intros phi rho; rewrite hci.
    destruct (SourceServices.checked_type env m r calls cv hcv phi rho) as [hw ht].
    split; [exact hw|split; [exact ht|]].
    unfold valueReading; rewrite (interp_closed (em_cval m) env phi value (fun _ => empty) rho hbound).
    exact (proj2 (value_typed cv value hcv hv phi rho)).
  - intros v he phi rho; rewrite (hcval v he); split.
    + exact (proj1 (value_typed cv value hcv hv phi rho)).
    + apply interp_closed; exact hbound.
  - rewrite hname; intro he; rewrite he in hunres; vm_compute in hunres; discriminate.
  - rewrite hname; intro he; rewrite he in hunres; vm_compute in hunres; discriminate.
  - rewrite hname; intro he; rewrite he in hunres; vm_compute in hunres; discriminate.
Defined.
Definition install_growth : forall cv value ci,
  toConstantVal ci=cv -> (forall v, const_value ci=Some v -> v=value) ->
  checkConstantVal ops env cv=ret tt -> checkValue ops env cv value=ret tt ->
  {out : EnvModel (mkEnv (ci::env_consts env) (env_tables env)) &
    EnvironmentGrowth.Grows env (em_cval m) (mkEnv (ci::env_consts env) (env_tables env)) (em_cval out) /\
    forall phi, em_cval out (ci_name ci) phi=valueReading value phi}.
Proof.
  intros cv value ci hci hcval hcv hv; exists (install_checked cv value ci hci hcval hcv hv); split.
  - change (EnvironmentGrowth.Grows env (em_cval m) (mkEnv (ci::env_consts env) (env_tables env))
      (extend_cval (em_cval m) (ci_name ci) (valueReading value))).
    apply EnvironmentGrowth.grows_step; [constructor|].
    assert (hname : ci_name ci=cv_name cv) by (rewrite <-hci; destruct ci; reflexivity).
    rewrite hname; exact (proj1 (checkConstantVal_inv ops env cv hcv)).
  - intro phi; change (extend_cval (em_cval m) (ci_name ci) (valueReading value) (ci_name ci) phi=valueReading value phi).
    apply extend_cval_same.
Defined.
Definition defn_install : forall cv value hint env',
  checkConstantVal ops env cv=ret tt -> checkDefnVal ops env cv value hint=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    forall phi, em_cval out (cv_name cv) phi=valueReading value phi}.
Proof.
  intros cv value hint env' hcv h; destruct (defn_run ops env cv value hint env' h) as [hv ->].
  apply (install_growth cv value (CIDefn cv value hint) eq_refl); [intros v he; inversion he; reflexivity|exact hcv|exact hv].
Defined.
Definition opaque_install : forall cv value env',
  checkConstantVal ops env cv=ret tt -> checkOpaqueVal ops env cv value=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    forall phi, em_cval out (cv_name cv) phi=valueReading value phi}.
Proof.
  intros cv value env' hcv h; destruct (opaque_run ops env cv value env' h) as [hv ->].
  apply (install_growth cv value (CIAxiom cv) eq_refl); [intros v he; discriminate|exact hcv|exact hv].
Defined.
Definition theorem_install : forall cv value env',
  checkConstantVal ops env cv=ret tt -> checkThmVal ops env cv value=ret env' ->
  {out : EnvModel env' & EnvironmentGrowth.Grows env (em_cval m) env' (em_cval out) /\
    forall phi, em_cval out (cv_name cv) phi=valueReading value phi}.
Proof.
  intros cv value env' hcv h; destruct (theorem_run ops env cv value env' h) as [hv [-> rest]].
  apply (install_growth cv value (CIThm cv) eq_refl); [intros v he; discriminate|exact hcv|exact hv].
Defined.
End Values.
End SourceValues.
Print Assumptions SourceValues.value_typed.
Print Assumptions SourceValues.install_checked.
Print Assumptions SourceValues.defn_install.
Print Assumptions SourceValues.opaque_install.
Print Assumptions SourceValues.theorem_install.
