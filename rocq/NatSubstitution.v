(** Reading across the actual definition installation. On the monomorphic
    shallow fragment of structural Nat equations, substituting the stored
    value before insertion equals reading the original equation afterward. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend
  BlockPositivity MajorPreparation OpenTyping OpenSyntaxFacts SourceFrame SourceConstants SourceValues
  DeclaredValueLevels NatOperationChecks SourceReduction.
Import ListNotations.
Unset Implicit Arguments.
Module NatSubstitution.
Import BlockPositivity MajorPreparation OpenTyping OpenSyntaxFacts SourceFrame NatOperationChecks.
Fixpoint monoShallow e := match e with
  | ESort _ | EFVar _ _ | EConst _ []=>true
  | EApp a b=>monoShallow a && monoShallow b | _=>false end.
Lemma leaves : forall e n v, hasFvar v=false ->
  fvarLeaves (substConst0 n v e)=fvarLeaves e.
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih]; intros target replacement hv; cbn [substConst0]; try reflexivity.
  - destruct (Name_eqb c target && match us with []=>true|_=>false end); [apply SourceConstants.closed_leaves; exact hv|reflexivity].
  - cbn [fvarLeaves]; rewrite (ihf target replacement hv),(iha target replacement hv); reflexivity.
Qed.
Lemma frame : forall e d n v, Frame d v -> Frame d e -> Frame d (substConst0 n v e).
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih]; intros d target replacement hv he; cbn [substConst0]; try exact he.
  - destruct (Name_eqb c target && match us with []=>true|_=>false end); assumption.
  - apply SourceReduction.frame_app in he as [hf ha]; apply SourceReduction.frame_app; split; [apply ihf|apply iha]; assumption.
Qed.
Section Reading.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Hypothesis no_params : cv_lparams cv=[].
Hypothesis scope : SourceConstants.ClosedWithParams [] value.
Definition outEnv := mkEnv (CIDefn cv value hint::env_consts env) (env_tables env).
Definition outVal := extend_cval (em_cval m) (cv_name cv) (SourceValues.valueReading env m value).
Lemma mono_value : forall phi rho,
  SourceValues.valueReading env m value (Level_substFn phi [] [])=interp (em_cval m) env phi rho value.
Proof.
  intros phi rho; unfold SourceValues.valueReading.
  rewrite <-(interp_instL (em_cval m) (@em_cval_congr V ST env m) env phi [] [] value (fun _=>empty)).
  change (interp (em_cval m) env phi (fun _=>empty) (instL [] (map LParam []) value)=interp (em_cval m) env phi rho value).
  rewrite DeclaredValueLevels.expression_identity by exact (proj1 scope).
  apply interp_closed; apply bounded_spec; pose proof (proj2 (proj2 scope)); lia.
Qed.
Theorem reading : forall e, monoShallow e=true -> forall d phi rho,
  interp outVal outEnv phi rho (readAt d e)=
  interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value e)).
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intros h d phi rho; try discriminate; try reflexivity.
  - destruct us; [|discriminate].
    cbn [substConst0]; rewrite andb_true_r.
    destruct (Name_eqb c (cv_name cv)) eqn:hc.
    + apply Name_eqb_eq in hc; subst c.
      unfold readAt; rewrite (closeN_of_no_fvar value d 0 (proj1 (proj2 scope))).
      cbn [closeN interp]; unfold outEnv,Env_find; cbn [env_consts find_const ci_name toConstantVal cv_lparams].
      rewrite Name_eqb_refl; cbn [toConstantVal]; rewrite no_params; unfold outVal,extend_cval; rewrite Name_eqb_refl; apply mono_value.
    + assert (hrev : Name_eqb (cv_name cv) c=false).
      { apply Name_eqb_neq; intro he; subst c; rewrite Name_eqb_refl in hc; discriminate. }
      cbn [readAt closeN interp]; unfold outEnv,Env_find; cbn [env_consts find_const ci_name toConstantVal].
      change (ci_name (CIDefn cv value hint)) with (cv_name cv).
      rewrite hrev; destruct (find_const (env_consts env) c); [unfold outVal,extend_cval; rewrite hrev|]; reflexivity.
  - apply andb_true_iff in h as [hf ha].
    change (app (interp outVal outEnv phi rho (readAt d f)) (interp outVal outEnv phi rho (readAt d a))=
      app (interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value f)))
          (interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value a)))).
    rewrite (ihf hf d phi rho),(iha ha d phi rho); reflexivity.
Qed.
Theorem well_denoted : forall e, monoShallow e=true -> forall d phi rho,
  WellDenoted (em_cval m) env phi rho value ->
  WellDenoted outVal outEnv phi rho (readAt d e) ->
  WellDenoted (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value e)).
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intros h d phi rho hv hw; try discriminate; try exact hw.
  - destruct us; [|discriminate]; cbn [substConst0]; rewrite andb_true_r.
    destruct (Name_eqb c (cv_name cv)) eqn:hc.
    + unfold readAt; rewrite (closeN_of_no_fvar value d 0 (proj1 (proj2 scope))); exact hv.
    + assert (hrev : Name_eqb (cv_name cv) c=false).
      { apply Name_eqb_neq; intro he; subst c; rewrite Name_eqb_refl in hc; discriminate. }
      cbn [readAt closeN WellDenoted] in hw |- *.
      unfold outEnv,Env_find in hw; cbn [env_consts find_const ci_name toConstantVal] in hw.
      change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hw.
      rewrite hrev in hw; exact hw.
  - apply andb_true_iff in h as [hf ha].
    change (WellDenoted outVal outEnv phi rho (readAt d f) /\
      WellDenoted outVal outEnv phi rho (readAt d a) /\
      exists p A B, interp outVal outEnv phi rho (readAt d f) ∈ˢ piR p A B /\
        interp outVal outEnv phi rho (readAt d a) ∈ˢ A /\
        (p=true -> isPropFibres A B) /\ (p=false -> IsTy A)) in hw.
    destruct hw as [hwf [hwa [p [A [B hty]]]]].
    cbn [substConst0 readAt closeN WellDenoted]; split; [exact (ihf hf d phi rho hv hwf)|].
    split; [exact (iha ha d phi rho hv hwa)|].
    exists p,A,B; rewrite (reading f hf d phi rho),(reading a ha d phi rho) in hty; exact hty.
Qed.
End Reading.
End NatSubstitution.
Print Assumptions NatSubstitution.reading.
Print Assumptions NatSubstitution.well_denoted.
