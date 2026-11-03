(** Soundness of the exact bounded identity-wrapper reader. Runtime wrappers
    have no extra arity guard: arity is recovered from the existing reading. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SetTheory Syntax Denotes Semantics SpineModel BlockInstall BlockPositivity
  MajorPreparation PropRead OpenSyntaxFacts OpenTyping SourceFrame SourceContext SourceClaims SourceConstants
  SourceReduction SourceWhnf SourceSpines SourceIdentitySpines.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIdentityUnwrap.
Import BlockInstallation BlockPositivity MajorPreparation OpenSyntaxFacts OpenTyping SourceFrame SourceContext.
Section Wrappers.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name->nat).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Theorem one : forall d e c us cv value hint k j,
  getAppFn e=EConst c us -> Env_find env c=Some(CIDefn cv value hint) ->
  PropRead.lamProj 0 value=Some(k,j) -> length(getAppArgs e)=k ->
  SourceClaims.Red env m phi d e (nth (k-1-j) (getAppArgs e) e).
Proof.
  intros d e c us cv value hint k j hfn hfind hp hl hf.
  destruct (SourceIdentitySpines.projection value 0 k j hp) as [n [hk [hlams hj]]]; cbn in hk; subst n.
  assert (hi : k-1-j<length(getAppArgs e)) by lia.
  assert (hin : In (nth (k-1-j) (getAppArgs e) e) (getAppArgs e)) by (apply nth_In; exact hi).
  assert (hframes : Forall (Frame d) (getAppArgs e)).
  { apply (proj2 (proj1 (SourceSpines.frame (getAppArgs e) d (getAppFn e)) ltac:(rewrite mkAppN_getApp; exact hf))). }
  split; [exact (proj1 (Forall_forall _ _) hframes _ hin)|split].
  - intros l hleaf; pose proof (SourceSpines.arg_sub (getAppArgs e) (getAppFn e) _ hin l hleaf) as hout; rewrite mkAppN_getApp in hout; exact hout.
  - intros gamma rho hc hs hg hw hn.
    assert (harity : length us=length(cv_lparams cv)).
    { rewrite <- (mkAppN_getApp e),SourceSpines.reading,hfn in hw.
      destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
        (map (readAt d) (getAppArgs e)) (readAt d (EConst c us)) rho hw) as [hh _].
      change (exists ci, Env_find env c=Some ci /\ length us=length(cv_lparams(toConstantVal ci))) in hh.
      destruct hh as [ci [hci hlen]]; rewrite hfind in hci; inversion hci; subst ci; exact hlen. }
    assert (chain : SourceClaims.Red env m phi d e (nth (k-1-j) (getAppArgs e) e)).
    { rewrite <- (mkAppN_getApp e) at 1; rewrite hfn.
      eapply SourceReduction.trans.
      - apply SourceWhnf.app_args; apply SourceConstants.delta with (ci:=CIDefn cv value hint).
        + exact hfind.
        + reflexivity.
        + exact harity.
        + exact (definition_scope c cv value hint hfind).
      - rewrite nth_indep with (d':=instantiateLevels (cv_lparams cv) us value) by exact hi.
        apply SourceIdentitySpines.projected.
        + exact (SourceIdentitySpines.levels k value (EBVar j) hlams (cv_lparams cv) us).
        + exact hl.
        + exact hj.
        + eapply Forall_impl; [|exact hframes]; intros x hx; exact (proj1 (proj2 hx)). }
    exact (proj2 (proj2 (chain hf)) gamma rho hc hs hg hw hn).
Qed.
Theorem bounded : forall fuel d e,
  SourceClaims.Red env m phi d e (PropRead.unwrapIdDefs env fuel e).
Proof.
  induction fuel as [|fuel ih]; intros d e; cbn [PropRead.unwrapIdDefs]; [apply SourceReduction.refl|].
  destruct (getAppFn e) as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn idx sub] eqn:hfn;
    try apply SourceReduction.refl.
  destruct (Env_find env c) as [ci|] eqn:hfind; [|apply SourceReduction.refl].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv maj pre rules]; try apply SourceReduction.refl.
  destruct (PropRead.lamProj 0 value) as [[k j]|] eqn:hp; [|apply SourceReduction.refl].
  destruct ((k <=? length(getAppArgs e)) && (length(getAppArgs e)=?k)) eqn:hl; [|apply SourceReduction.refl].
  apply andb_true_iff in hl as [_ hl]; apply Nat.eqb_eq in hl.
  eapply SourceReduction.trans; [exact (one d e c us cv value hint k j hfn hfind hp hl)|apply ih].
Qed.
End Wrappers.
End SourceIdentityUnwrap.
Print Assumptions SourceIdentityUnwrap.bounded.
