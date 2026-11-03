(** Persistent WF certificate invariant through actual fresh declarations.
    This retains the gate's exact pins and its proved characteristic clauses. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics Kernel BlockInstall
  CoreNative CoreReduction CoreLiterals OpenTyping SourceKnot SourceValues SourceCapabilities
  LiteralSound EnvironmentGrowth GrowingReading NatOperationChecks NatOperationGrowth
  NatEquationContext NatEquationInstall NatWfChecks NatWfRunFacts NatWfTyping NatWfStatements NatWfAccepted.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfInvariant.
Import BlockInstallation CoreNative CoreReduction CoreLiterals OpenTyping SourceCapabilities NatOperationChecks NatEquationContext NatWfChecks.
Lemma guard_growth : forall env env' c, LookupExt env env' ->
  divModEnvGuard env c=true -> divModEnvGuard env' c=true.
Proof.
  intros env env' c hl h; unfold divModEnvGuard in *; repeat rewrite andb_true_iff in *.
  destruct h as [[[[hg hp] he] ht] hf]; repeat split.
  - exact (NatOperationGrowth.guard env env' c hl hg).
  - exact (NatOperationGrowth.dependencies env env' c hl hp).
  - destruct (Env_find env eqName) as [ci|] eqn:heq; [|discriminate]; rewrite (hl eqName ci heq); exact he.
  - destruct (Env_find env boolTrueName) as [ci|] eqn:heq; [|discriminate]; rewrite (hl boolTrueName ci heq); exact ht.
  - destruct (Env_find env boolFalseName) as [ci|] eqn:heq; [|discriminate]; rewrite (hl boolFalseName ci heq); exact hf.
Qed.
Section Invariant.
Context {V : Type} `{ST : SetTheory V}.
Definition Certified env (cv : Name->(Name->nat)->V) := forall phi c,
  Name_mem c natOpWfNames=true -> natOpStored env c=true ->
  divModEnvGuard env c=true /\ Forall (NatWfAccepted.Holds env cv phi) (divModCertStmts c).
Theorem empty : forall cv, Certified Env_empty cv.
Proof. intros cv phi c hc hs; discriminate. Qed.
Lemma holds_growth : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  EnvironmentGrowth.Grows env (em_cval m) env' (em_cval m') -> forall phi c,
  Name_mem c natOpWfNames=true -> divModEnvGuard env c=true ->
  Forall (NatWfAccepted.Holds env (em_cval m) phi) (divModCertStmts c) ->
  Forall (NatWfAccepted.Holds env' (em_cval m') phi) (divModCertStmts c).
Proof.
  intros env m env' m' growth phi c hc hg old.
  pose proof hg as h; unfold divModEnvGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[[[h _] _] _] _].
  unfold natOpGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[hn _] _].
  destruct (LiteralSound.nat_guard env hn) as [hNat _].
  apply Forall_forall; intros stmt hin rho hs hhyps.
  destruct (NatEquationContext.sat_members env' m' phi rho hs) as [hy hx].
  pose proof (proj1 (NatEquationContext.nat_grade env m phi hNat rho)) as hwN.
  pose proof (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') growth phi natTy rho hwN)) as heN.
  rewrite heN in hy,hx; pose proof (NatEquationContext.members_sat env m phi hNat rho hy hx) as hs0.
  pose proof (NatWfStatements.all_typed env 2 gamma c hc hg ltac:(repeat split; reflexivity)) as ht.
  apply Forall_forall with (x:=stmt) in ht; [|exact hin]; destruct ht as [hth hte].
  apply Forall_forall with (x:=stmt) in old; [|exact hin].
  assert (hhyps0 : Forall (fun h=>exists witness, witness ∈ˢ interp (em_cval m) env phi rho (readAt 2 h)) (fst stmt)).
  { apply Forall_forall; intros hyp hi.
    apply Forall_forall with (x:=hyp) in hth; [|exact hi].
    apply Forall_forall with (x:=hyp) in hhyps; [|exact hi]; destruct hhyps as [w hm].
    pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hth rho hs0)) as hw.
    rewrite (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') growth phi (readAt 2 hyp) rho hw)) in hm.
    exists w; exact hm. }
  destruct (old rho hs0 hhyps0) as [w hm]; exists w.
  pose proof (proj1 (@infer_sound V ST env m phi gamma _ _ hte rho hs0)) as hw.
  rewrite (proj1 (GrowingReading.typed env (em_cval m) env' (em_cval m') growth phi (readAt 2 (snd stmt)) rho hw)); exact hm.
Qed.
Theorem conservative : forall env (m : EnvModel env) env' (m' : EnvModel env'),
  EnvironmentGrowth.Grows env (em_cval m) env' (em_cval m') ->
  (forall c, Name_mem c natOpWfNames=true -> natOpStored env' c=true -> natOpStored env c=true) ->
  Certified env (em_cval m) -> Certified env' (em_cval m').
Proof.
  intros env m env' m' hg reflect inv phi c hc hs; destruct (inv phi c hc (reflect c hc hs)) as [hguard he].
  split; [apply (guard_growth env env' c (growth_lookups env (em_cval m) env' (em_cval m') hg)); exact hguard|].
  exact (holds_growth env m env' m' hg phi c hc hguard he).
Qed.
Theorem pins : forall env cv, Certified env cv -> forall (phi : Name->nat) c,
  Name_mem c natOpWfNames=true -> natOpStored env c=true ->
  natOpGuard env c=true /\ natOpStoredOk env c=true.
Proof.
  intros env cv inv phi c hc hs; pose proof (proj1 (inv phi c hc hs)) as h.
  unfold divModEnvGuard in h; repeat rewrite andb_true_iff in h; destruct h as [[[[hg hp] _] _] _].
  split; [exact hg|apply forallb_forall with (x:=c) in hp; [exact hp|apply NatWfRunFacts.self_dependency; exact hc]].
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
Theorem definition : Certified env (em_cval m) -> forall pins,
  (Name_mem (cv_name cv) natOpWfNames=true -> checkDivModPin ops pins env outEnv (cv_name cv)=ret tt) ->
  Certified outEnv (em_cval outModel).
Proof.
  intros inv pins hcheck phi c hc hs; destruct (Name_eqb (cv_name cv) c) eqn:hn.
  - apply Name_eqb_eq in hn; subst c; split.
    + exact (proj1 (NatWfRunFacts.checked ops pins env outEnv (cv_name cv) (hcheck hc))).
    + exact (NatWfAccepted.clauses env m r calls cv value hint checked_type checked_value hc pins (hcheck hc) phi).
  - assert (hs0 : natOpStored env c=true).
    { unfold natOpStored,outEnv,NatEquationInstall.outEnv,Env_find in hs.
      cbn [env_consts find_const] in hs; change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hs.
      rewrite hn in hs; exact hs. }
    destruct (inv phi c hc hs0) as [hg he].
    pose proof (NatEquationInstall.growth env m r calls cv value hint checked_type checked_value) as growth.
    split; [exact (guard_growth env outEnv c (growth_lookups env (em_cval m) outEnv (em_cval outModel) growth) hg)|].
    exact (holds_growth env m outEnv outModel growth phi c hc hg he).
Qed.
End CheckedDefinition.
End Invariant.
End NatWfInvariant.
Print Assumptions NatWfInvariant.definition.
Print Assumptions NatWfInvariant.pins.
