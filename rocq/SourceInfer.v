(** All full-grade source inference branches, with installed projection-table
    typing exposed as the remaining table obligation. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall CoreLiterals
  CoreReduction CoreInference SourceClaims SourceConstants SourceFull SourcePropExecution.
Unset Implicit Arguments.
Module SourceInfer.
Import BlockInstallation CoreReduction CoreInference.
Section Full.
Context {V : Type} `{ST : SetTheory V}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (r : Calls).
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)).
Hypothesis infer_calls : forall d e T, infer r env d e=ret T -> SourceClaims.Full env m phi d e T.
Hypothesis whnf_calls : forall d e e', whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis defeq_calls : forall d a b, defeq r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis eager_calls : forall d a b, defeqE r env d a b=ret true -> SourceClaims.DefEq env m phi d a b.
Hypothesis projection_table : forall d sn i e te te' T,
  inferProjection env sn i e te'=ret T -> SourceClaims.Full env m phi d e te ->
  SourceClaims.Red env m phi d te te' -> SourceClaims.Full env m phi d (EProj sn i e) T.
Lemma sort_call : forall d e u, ensureSort r env d e=ret u -> SourceClaims.Red env m phi d e (ESort u).
Proof. intros d e u h; apply whnf_calls; apply SourcePropExecution.ensure_sort; exact h. Qed.
Lemma argument_call : forall d a ta A, defeqArg r env d a ta A=ret true -> SourceClaims.DefEq env m phi d ta A.
Proof. intros d a ta A h; unfold defeqArg in h; destruct (isEagerReduce a); [apply eager_calls|apply defeq_calls]; exact h. Qed.
Theorem body : forall d e T, inferBody r env d e=ret T -> SourceClaims.Full env m phi d e T.
Proof.
  intros d e T h; unfold inferBody,CoreInference.body in h; destruct e; try discriminate.
  - destruct (n <? d); inversion h; subst; apply SourceClaims.full_fvar.
  - inversion h; subst; apply SourceClaims.full_sort.
  - destruct (Env_find env n) as [ci|] eqn:hf.
    + apply bind_ok in h as [[] [hg h]]; unfold guard in hg; destruct (length l =? length (cv_lparams (toConstantVal ci))) eqn:hl; try discriminate.
      inversion h; subst; apply Nat.eqb_eq in hl; apply SourceConstants.infer with (ci:=ci); [exact hf|exact hl|exact (declaration_scope n ci hf)].
    + unfold unknownConstError in h; destruct (Name_eqb n sorryAxName); discriminate.
  - apply bind_ok in h as [tf [hf h]]; apply bind_ok in h as [tf' [htf h]].
    destruct tf'; try discriminate.
    apply bind_ok in h as [[] [hcheck h]]; apply bind_ok in hcheck as [ta [ha hcheck]].
    apply bind_ok in hcheck as [eq [he hcheck]]; unfold guard in hcheck; destruct eq; try discriminate.
    inversion h; subst; eapply SourceFull.application; [apply infer_calls; exact hf|apply whnf_calls; exact htf|apply infer_calls; exact ha|apply argument_call with (a:=e2); exact he].
  - apply bind_ok in h as [[] [hA h]]; apply bind_ok in hA as [s [hs hA]].
    apply bind_ok in hA as [u [hu hA]]; apply bind_ok in h as [bt [hb h]].
    inversion h; subst; eapply SourceFull.lambda; [apply infer_calls; exact hs|apply sort_call; exact hu|apply infer_calls; exact hb].
  - apply bind_ok in h as [s [hs h]]; apply bind_ok in h as [u [hu h]].
    apply bind_ok in h as [t [ht h]]; apply bind_ok in h as [v [hv h]].
    inversion h; subst; eapply SourceFull.pi; [apply infer_calls; exact hs|apply sort_call; exact hu|apply infer_calls; exact ht|apply sort_call; exact hv].
  - apply bind_ok in h as [[] [hcheck h]]; apply bind_ok in hcheck as [s [hs hcheck]].
    apply bind_ok in hcheck as [u [hu hcheck]]; apply bind_ok in hcheck as [tv [hv hcheck]].
    eapply SourceFull.letE; [apply infer_calls; exact hv|apply infer_calls; exact h].
  - destruct l.
    + destruct (CoreLiterals.natLitSupported env) eqn:hs; inversion h; subst; apply SourceClaims.full_nat; exact hs.
    + destruct (CoreLiterals.strLitSupported env) eqn:hs; inversion h; subst; apply SourceClaims.full_str; exact hs.
  - apply bind_ok in h as [te [he h]]; apply bind_ok in h as [te' [hw h]].
    eapply projection_table; [exact h|apply infer_calls; exact he|apply whnf_calls; exact hw].
Qed.
End Full.
End SourceInfer.
Print Assumptions SourceInfer.body.
