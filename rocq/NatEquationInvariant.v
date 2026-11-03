(** The structural Nat certificate invariant is created by actual checked
    definitions and persists through later fresh checked definitions. It
    entails the runtime ground laws, without an arithmetic-value oracle. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel
  BlockInstall OpenTyping SourceClaims SourceValues SourceServices SourceKnot
  CoreReduction CoreNative CoreLiterals LiteralSound SourceCapabilities
  EnvironmentGrowth GrowingReading NatOperationChecks NatOperationGrowth
  NatEquationContext NatEquationTyping NatEquationInstall NatEquationLaws
  NatRecurrenceValues NatRecurrenceGround.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationInvariant.
Import BlockInstallation OpenTyping CoreReduction CoreNative CoreLiterals
  NatOperationChecks NatEquationContext.
Section Invariant.
Context {V : Type} `{ST : SetTheory V}.
Definition Holds env (cv : Name -> (Name -> nat) -> V) phi c := forall rho,
  Sat cv env phi gamma rho -> forall ab, In ab (natOpEquations 0 c) ->
  interp cv env phi rho (readAt 2 (fst ab))=interp cv env phi rho (readAt 2 (snd ab)).
Definition Certified env (cv : Name -> (Name -> nat) -> V) := forall phi c,
  Name_mem c natOpNames=true -> natOpStored env c=true ->
  natOpGuard env c=true /\ forallb (natOpStoredOk env) (natOpDeps c)=true /\ Holds env cv phi c.
Theorem empty : forall cv, Certified Env_empty cv.
Proof. intros cv phi c hc hs; discriminate. Qed.
Lemma holds_growth : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  EnvironmentGrowth.Grows env (em_cval m) env' (em_cval m') -> forall phi c,
  Name_mem c natOpNames=true -> natOpGuard env c=true ->
  forallb (natOpStoredOk env) (natOpDeps c)=true -> Holds env (em_cval m) phi c ->
  Holds env' (em_cval m') phi c.
Proof.
  intros env m env' m' hg phi c hc hguard hp he rho hs ab hi.
  pose proof hguard as h; unfold natOpGuard in h; apply andb_true_iff in h as [h _]; apply andb_true_iff in h as [hn _].
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  destruct (NatEquationContext.sat_members env' m' phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hNat rho)) as hwN.
  pose proof (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') hg phi natTy rho hwN)) as heN.
  rewrite heN in hy,hx.
  pose proof (NatEquationContext.members_sat env m phi hNat rho hy hx) as hs0.
  pose proof (NatEquationTyping.equations env c hc hguard hp) as ht.
  apply Forall_forall with (x:=ab) in ht; [|exact hi]; destruct ht as [t [ha hb]].
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ ha rho hs0)) as hwa.
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hb rho hs0)) as hwb.
  rewrite (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') hg phi (readAt 2 (fst ab)) rho hwa)),
    (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') hg phi (readAt 2 (snd ab)) rho hwb)).
  exact (he rho hs0 ab hi).
Qed.
Theorem conservative : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  EnvironmentGrowth.Grows env (em_cval m) env' (em_cval m') ->
  (forall c, Name_mem c natOpNames=true -> natOpStored env' c=true -> natOpStored env c=true) ->
  Certified env (em_cval m) -> Certified env' (em_cval m').
Proof.
  intros env m env' m' hg reflect inv phi c hc hs.
  destruct (inv phi c hc (reflect c hc hs)) as [hguard [hp he]].
  pose proof (SourceCapabilities.growth_lookups env (em_cval m) env' (em_cval m') hg) as hl.
  split; [exact (NatOperationGrowth.guard env env' c hl hguard)|split].
  - exact (NatOperationGrowth.dependencies env env' c hl hp).
  - exact (holds_growth env m env' m' hg phi c hc hguard hp he).
Qed.
Theorem ground : forall env (m : EnvModel env), Certified env (em_cval m) -> forall phi c a b out,
  Name_mem c natOpNames=true -> Name_mem c binaryNames=true -> natOpStored env c=true ->
  natOpResult c a b=Some out -> forall rho,
  WellDenoted (em_cval m) env phi rho out /\
  interp (em_cval m) env phi rho (EApp (EApp (EConst c []) (ELit (LitNat a))) (ELit (LitNat b)))=
  interp (em_cval m) env phi rho out.
Proof.
  intros env m inv phi c a b out hc hbin hs hr rho.
  assert (guards : forall c, Name_mem c natOpNames=true -> NatRecurrenceGround.enabled env c -> natOpGuard env c=true).
  { intros n hn he; exact (proj1 (inv phi n hn he)). }
  assert (certificates : forall c, Name_mem c natOpNames=true -> NatRecurrenceGround.enabled env c -> Holds env (em_cval m) phi c).
  { intros n hn he; exact (proj2 (proj2 (inv phi n hn he))). }
  pose proof (NatEquationLaws.laws env m phi guards certificates) as laws.
  exact (NatRecurrenceGround.structural env (em_cval m) phi laws c a b out hc hbin hs (guards c hc hs) hr rho).
Qed.
Section CheckedDefinition.
Variable (env : Env) (m : EnvModel env) (r : Calls).
Hypothesis calls : forall phi, SourceKnot.Sound env m phi r.
Variable (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Let ops := checkerOps r.
Hypothesis checked_type : checkConstantVal ops env cv=ret tt.
Hypothesis checked_value : SourceValues.checkValue ops env cv value=ret tt.
Let outEnv := NatEquationInstall.outEnv env cv value hint.
Let outModel := NatEquationInstall.outModel env m r calls cv value hint checked_type checked_value.
Theorem definition : Certified env (em_cval m) ->
  checkStructural ops env outEnv (cv_name cv)=ret tt -> Certified outEnv (em_cval outModel).
Proof.
  intros inv hcheck phi c hc hs.
  destruct (Name_eqb (cv_name cv) c) eqn:hn.
  - apply Name_eqb_eq in hn; subst c.
    destruct (structural_inv ops env outEnv (cv_name cv) hc hcheck) as [hg [hp rest]].
    split; [exact hg|split; [exact hp|]].
    exact (NatEquationInstall.equations_final env m r calls cv value hint checked_type checked_value hc hcheck phi).
  - assert (hs0 : natOpStored env c=true).
    { unfold natOpStored,outEnv,NatEquationInstall.outEnv,Env_find in hs.
      cbn [env_consts find_const] in hs; change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hs.
      rewrite hn in hs; exact hs. }
    destruct (inv phi c hc hs0) as [hg [hp he]].
    pose proof (NatEquationInstall.growth env m r calls cv value hint checked_type checked_value) as growth.
    pose proof (SourceCapabilities.growth_lookups env (em_cval m) outEnv (em_cval outModel) growth) as hl.
    split; [exact (NatOperationGrowth.guard env outEnv c hl hg)|split].
    + exact (NatOperationGrowth.dependencies env outEnv c hl hp).
    + exact (holds_growth env m outEnv outModel growth phi c hc hg hp he).
Qed.
End CheckedDefinition.
End Invariant.
End NatEquationInvariant.
Print Assumptions NatEquationInvariant.definition.
Print Assumptions NatEquationInvariant.ground.
