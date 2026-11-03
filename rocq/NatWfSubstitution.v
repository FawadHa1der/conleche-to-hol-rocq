(** Self-substitution crossing for WF statements, which additionally use
    the polymorphic Eq head. Only the substituted constant is monomorphic;
    other constants retain their actual supplied universe levels. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import SetTheory Syntax Denotes Semantics EnvExtend
  OpenTyping SourceConstants SourceValues NatOperationChecks NatSubstitution.
Import ListNotations.
Unset Implicit Arguments.
Module NatWfSubstitution.
Import OpenTyping NatOperationChecks.
Fixpoint fragment n e := match e with
  | EFVar _ _ | ESort _=>true
  | EConst c us=>if Name_eqb c n then match us with []=>true|_=>false end else true
  | EApp a b=>fragment n a && fragment n b | _=>false end.
Section Reading.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (cv : ConstantVal) (value : Expr) (hint : ReducibilityHint).
Hypothesis no_params : cv_lparams cv=[].
Hypothesis scope : SourceConstants.ClosedWithParams [] value.
Let outEnv := NatSubstitution.outEnv env cv value hint.
Let outVal := NatSubstitution.outVal env m cv value.
Theorem reading : forall e, fragment (cv_name cv) e=true -> forall d phi rho,
  interp outVal outEnv phi rho (readAt d e)=
  interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value e)).
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intros h d phi rho; try discriminate; try reflexivity.
  - cbn [fragment] in h; cbn [substConst0]; destruct (Name_eqb c (cv_name cv)) eqn:hc.
    + destruct us; [|discriminate]; apply Name_eqb_eq in hc; subst c.
      change (interp (NatSubstitution.outVal env m cv value) (NatSubstitution.outEnv env cv value hint) phi rho (readAt d (EConst (cv_name cv) []))=
        interp (em_cval m) env phi rho (readAt d value)).
      pose proof (NatSubstitution.reading env m cv value hint no_params scope (EConst (cv_name cv) []) eq_refl d phi rho) as he.
      cbn [substConst0] in he; rewrite Name_eqb_refl in he; exact he.
    + assert (hrev : Name_eqb (cv_name cv) c=false).
      { apply Name_eqb_neq; intro he; subst c; rewrite Name_eqb_refl in hc; discriminate. }
      cbn [andb]; cbn [readAt closeN interp]; unfold outEnv,NatSubstitution.outEnv,Env_find; cbn [env_consts find_const].
      change (ci_name (CIDefn cv value hint)) with (cv_name cv); rewrite hrev.
      destruct (find_const (env_consts env) c); [unfold outVal,NatSubstitution.outVal,extend_cval; rewrite hrev|]; reflexivity.
  - apply andb_true_iff in h as [hf ha].
    change (app (interp outVal outEnv phi rho (readAt d f)) (interp outVal outEnv phi rho (readAt d a))=
      app (interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value f)))
          (interp (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value a)))).
    rewrite (ihf hf d phi rho),(iha ha d phi rho); reflexivity.
Qed.
Theorem well_denoted : forall e, fragment (cv_name cv) e=true -> forall d phi rho,
  WellDenoted (em_cval m) env phi rho value ->
  WellDenoted outVal outEnv phi rho (readAt d e) ->
  WellDenoted (em_cval m) env phi rho (readAt d (substConst0 (cv_name cv) value e)).
Proof.
  induction e as [i|i ty ih|u|c us|f ihf a iha|A ihA b ihb|A ihA B ihB|A ihA v ihv b ihb|lit|sn i e ih];
    intros h d phi rho hv hw; try discriminate; try exact hw.
  - cbn [fragment] in h; cbn [substConst0]; destruct (Name_eqb c (cv_name cv)) eqn:hc.
    + destruct us; [|discriminate]; cbn [andb].
      unfold readAt; rewrite (closeN_of_no_fvar value d 0 (proj1 (proj2 scope))); exact hv.
    + assert (hrev : Name_eqb (cv_name cv) c=false).
      { apply Name_eqb_neq; intro he; subst c; rewrite Name_eqb_refl in hc; discriminate. }
      cbn [andb]; cbn [readAt closeN WellDenoted] in hw |- *.
      unfold outEnv,NatSubstitution.outEnv,Env_find in hw; cbn [env_consts find_const] in hw.
      change (ci_name (CIDefn cv value hint)) with (cv_name cv) in hw; rewrite hrev in hw; exact hw.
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
End NatWfSubstitution.
Print Assumptions NatWfSubstitution.reading.
Print Assumptions NatWfSubstitution.well_denoted.
