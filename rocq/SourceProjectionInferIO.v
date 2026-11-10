(** Actual infer-only branches with projection typing derived from installed
    field semantics and the normalizer's syntactic Pi rigidity. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import SetTheory Syntax Denotes Semantics BlockInstall CoreLiterals
  CoreReduction CoreInference CoreKnot CoreRigid SourceClaims SourceConstants SourceIO
  SourceIOPi SourcePropExecution SourceProjectionTypes SourceProjectionFrames SourceProjectionTyping ProjectionPoint.
Unset Implicit Arguments.
Module SourceProjectionInferIO.
Import BlockInstallation CoreReduction CoreInference.
Section IO.
Context {V : Type} `{ST : SetTheory V} `{PP : @ProjectionPoint V ST}.
Variable (env : Env) (m : EnvModel env) (phi : Name -> nat) (r : Calls).
Hypothesis declaration_scope : forall c ci, Env_find env c=Some ci ->
  SourceConstants.ClosedWithParams (cv_lparams (toConstantVal ci)) (cv_type (toConstantVal ci)).
Hypothesis io_calls : forall d e T, inferIO r env d e=ret T -> SourceClaims.IO env m phi d e T.
Hypothesis whnf_calls : forall d e e', whnf r env d e=ret e' -> SourceClaims.Red env m phi d e e'.
Hypothesis rigid : forall d A B out, whnf r env d (EForall A B)=ret out -> out=EForall A B.
Hypothesis projection_scope:SourceProjectionFrames.Scoped env.
Hypothesis projection_types:SourceProjectionTypes.Holds env(em_cval m).
Lemma sort_call : forall d e u, ensureSort (ioView r) env d e=ret u ->
  SourceClaims.Red env m phi d e (ESort u) /\ (forall A B, e=EForall A B -> ESort u=e).
Proof.
  intros d e u h; apply SourcePropExecution.ensure_sort in h; split.
  - apply whnf_calls; exact h.
  - intros A B he; rewrite he in h |- *; apply rigid with (d:=d); exact h.
Qed.
Theorem body : forall d e T, inferBodyIO (ioView r) env d e=ret T -> SourceClaims.IO env m phi d e T.
Proof.
  intros d e T h; unfold inferBodyIO,CoreInference.body in h; destruct e; try discriminate.
  - destruct (n <? d); inversion h; subst; apply SourceClaims.full_io,SourceClaims.full_fvar.
  - inversion h; subst; apply SourceClaims.full_io,SourceClaims.full_sort.
  - destruct (Env_find env n) as [ci|] eqn:hf.
    + apply bind_ok in h as [[] [hg h]]; unfold guard in hg; destruct (length l =? length (cv_lparams (toConstantVal ci))) eqn:hl; try discriminate.
      inversion h; subst; apply Nat.eqb_eq in hl; apply SourceClaims.full_io.
      apply SourceConstants.infer with (ci:=ci); [exact hf|exact hl|exact (declaration_scope n ci hf)].
    + unfold unknownConstError in h; destruct (Name_eqb n sorryAxName); discriminate.
  - apply bind_ok in h as [tf [hf h]]; apply bind_ok in h as [tf' [htf h]].
    destruct tf'; try discriminate; cbn [bind ret] in h; inversion h; subst.
    eapply SourceIO.application; [apply io_calls; exact hf|apply whnf_calls; exact htf|].
    intros A B he; rewrite he in htf |- *; apply rigid with (d:=d); exact htf.
  - cbn [bind ret] in h; apply bind_ok in h as [bt [hb h]]; inversion h; subst.
    apply SourceIO.lambda; apply io_calls; exact hb.
  - apply bind_ok in h as [s [hs h]]; apply bind_ok in h as [u [hu h]].
    apply bind_ok in h as [t [ht h]]; apply bind_ok in h as [v [hv h]]; inversion h; subst.
    destruct (sort_call d s u hu) as [hru hrigu]; destruct (sort_call (S d) t v hv) as [hrv hrigv].
    eapply SourceIOPi.pi; [apply io_calls; exact hs|exact hru|exact hrigu|apply io_calls; exact ht|exact hrv|exact hrigv].
  - apply SourceIO.letE; apply io_calls; exact h.
  - destruct l.
    + destruct (CoreLiterals.natLitSupported env) eqn:hs; inversion h; subst; apply SourceClaims.full_io,SourceClaims.full_nat; exact hs.
    + destruct (CoreLiterals.strLitSupported env) eqn:hs; inversion h; subst; apply SourceClaims.full_io,SourceClaims.full_str; exact hs.
  - apply bind_ok in h as [te [he h]]; apply bind_ok in h as [te' [hw h]].
    eapply SourceProjectionTyping.io;[exact projection_scope|exact projection_types|exact PP|exact h|apply io_calls;exact he|apply whnf_calls;exact hw|].
    intros A B ht;subst te;exact(rigid d A B te' hw).
Qed.
End IO.
End SourceProjectionInferIO.
Print Assumptions SourceProjectionInferIO.body.
