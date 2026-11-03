(** Source weak-head reduction composition. Primitive iota/native/projection
    certificates remain explicit; beta, zeta, actual definition unfolding,
    application/projection congruence and the internal loop are proved here. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory ProjectionPoint Syntax Denotes Semantics
  BlockInstall MajorPreparation CoreNative CoreReduction SourceClaims SourceReduction
  SourceConstants SourceProjection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceWhnf.
Import BlockInstallation CoreReduction.
Local Opaque whnfLoopFuel whnfCoreLoopFuel.
Section Reduction.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat).
Hypothesis definition_scope : forall c cv value hint, Env_find env c=Some (CIDefn cv value hint) ->
  SourceConstants.ClosedWithParams (cv_lparams cv) value.
Lemma app_args : forall args d f f', SourceClaims.Red env m phi d f f' ->
  SourceClaims.Red env m phi d (mkAppN f args) (mkAppN f' args).
Proof.
  induction args as [|a args ih]; intros d f f' h; cbn [mkAppN]; [exact h|].
  apply ih,SourceReduction.appFn; exact h.
Qed.
Theorem unfold : forall d e e', unfoldDefinition env e=Some e' -> SourceClaims.Red env m phi d e e'.
Proof.
  intros d e e' h; unfold unfoldDefinition in h.
  destruct (getAppFn e) as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn idx sub] eqn:hh; try discriminate.
  destruct (Env_find env c) as [ci|] eqn:hc; try discriminate.
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv maj pre rules]; try discriminate.
  destruct (length us =? length (cv_lparams cv)) eqn:hl; try discriminate.
  inversion h; subst e'; apply Nat.eqb_eq in hl.
  rewrite <- (mkAppN_getApp e) at 1; rewrite hh; apply app_args.
  apply SourceConstants.delta with (ci:=CIDefn cv value hint); [exact hc|reflexivity|exact hl|].
  exact (definition_scope c cv value hint hc).
Qed.
Variable (mode : CheckMode) (r : Calls).
Hypothesis core_calls : forall cheap d e e', whnfCore r cheap env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis whnf_calls : forall d e e', whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis iota_steps : forall d e e', MajorPreparation.runIota mode (majorCalls r) env d e=ret (Some e') ->
  SourceClaims.Red env m phi d e e'.
Hypothesis projection_steps : forall d sn i e e', reduceProjCore mode r env d sn i e=ret (Some e') ->
  SourceClaims.Red env m phi d (EProj sn i e) e'.
Theorem core_body : forall cheap d e e', whnfCoreBody mode r env cheap d e=ret e' ->
  SourceClaims.Red env m phi d e e'.
Proof.
  intros cheap d e e' h; destruct e as [i|i ty|u|c us|f a|A b|A B|A v b|lit|sn idx sub];
    cbn [whnfCoreBody] in h; try discriminate;
    try solve [inversion h; subst; apply SourceReduction.refl].
  - apply bind_ok in h as [f' [hf h]].
    pose proof (SourceReduction.appFn env m phi d f f' a (core_calls cheap d f f' hf)) as hfirst.
    apply SourceReduction.trans with (e':=EApp f' a); [exact hfirst|].
    destruct f'; try solve [
      apply bind_ok in h as [step [hstep h]]; destruct step as [out|];
      [eapply SourceReduction.trans; [apply iota_steps; exact hstep|apply core_calls with (cheap:=cheap); exact h]
      |inversion h; subst; apply SourceReduction.refl]].
    apply SourceReduction.trans with (e':=instantiate1 f'2 a 0); [apply SourceReduction.beta|apply core_calls with (cheap:=cheap); exact h].
  - apply SourceReduction.trans with (e':=instantiate1 b v 0); [apply SourceReduction.zeta|apply core_calls with (cheap:=cheap); exact h].
  - apply bind_ok in h as [c [hc h]]; apply bind_ok in h as [step [hp h]].
    destruct step as [out|]; [|inversion h; subst; apply SourceReduction.refl].
    apply SourceReduction.trans with (e':=EProj sn idx c).
    + apply SourceProjection.reduction; destruct cheap; [apply core_calls with (cheap:=true)|apply whnf_calls]; exact hc.
    + apply SourceReduction.trans with (e':=out); [apply projection_steps; exact hp|apply core_calls with (cheap:=cheap); exact h].
Qed.
Hypothesis native_steps : forall d e e', CoreNative.reduceNat (checkerOps r) env d e=ret (Some e') ->
  SourceClaims.Red env m phi d e e'.
Theorem loop : forall budget d e e', whnfLoop r env d budget e=ret e' -> SourceClaims.Red env m phi d e e'.
Proof.
  induction budget as [|budget ih]; intros d e e' h; [discriminate|].
  cbn [whnfLoop] in h; unfold whnfStep in h.
  apply bind_ok in h as [e1 [hc h]]; apply bind_ok in h as [step [hn h]].
  apply SourceReduction.trans with (e':=e1); [apply core_calls with (cheap:=false); exact hc|].
  destruct step as [e2|].
  - apply SourceReduction.trans with (e':=e2); [apply native_steps; exact hn|apply ih; exact h].
  - destruct (unfoldDefinition env e1) as [e2|] eqn:hd.
    + apply SourceReduction.trans with (e':=e2); [apply unfold; exact hd|apply ih; exact h].
    + inversion h; subst; apply SourceReduction.refl.
Qed.
Theorem body : forall d e e', whnfBody r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Proof. intros d e e' h; exact (loop whnfLoopFuel d e e' h). Qed.
End Reduction.
End SourceWhnf.
Print Assumptions SourceWhnf.unfold.
Print Assumptions SourceWhnf.core_body.
Print Assumptions SourceWhnf.body.
