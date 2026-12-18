(** Semantic preservation in the actual ConLeche.Sat and
    ConLeche.WellDenoted predicates. All set-theoretic operations are
    those of ConLeche, including its impredicative product. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping.
From ConLeche Require Import SetTheory Syntax Denotes Semantics.
From Joint Require Import UniverseBridge SepSetModel SepBridge ProductBoundary.
Import ListNotations.
Set Implicit Arguments.

Section Validations.
Context {V : Type} {ST : SetTheory V}.
Variable cval : Name -> (Name -> nat) -> V.
Variable E : Env.
Variable phi : Name -> nat.
Variable U : nat.

Local Abbreviation lv := (vector phi U).
Local Abbreviation den := (interp cval E phi).
Local Abbreviation ok := (WellDenoted cval E phi).
Local Abbreviation run := (modelEval lv).
Local Definition models_ctx G := Sat cval E phi (map toCon G).

Lemma transfer_typed {G e A rho} :
  VCtxWF venv_empty U G -> VHasType venv_empty U G e A ->
  modelVal lv G rho ->
  den rho (toCon e) = run rho e /\ ok rho (toCon e).
Proof.
  intros wg h r. exact (transfer_strong cval E phi
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong VEnvWF_empty wg h))) r).
Qed.

(** Pointwise comparison suffices even if the metatheory has no
    function extensionality. *)
Lemma sat_model G : VCtxWF venv_empty U G ->
  forall rho, models_ctx G rho <->
    exists tau, modelVal lv G tau /\ forall i, rho i = tau i.
Proof.
  induction G as [|A G IH]; intros wg rho.
  - split; [intros _; exists rho; split; [constructor|auto]|intros _; exact I].
  - destruct wg as [wg [u ta]]. split.
    + intros [s [_ [_ m]]].
      destruct (proj1 (IH wg _) s) as [tau [r eq]].
      pose proof (proj1 (transfer_typed wg ta r)) as a.
      rewrite (interp_ext cval E phi (toCon A) eq), a in m.
      exists (modelPush (rho 0) tau). split; [exact (mv_cons _ _ r m)|].
      intros [|i]; [reflexivity|]. cbn [modelPush]. rewrite <- (eq i).
      unfold shiftE. rewrite Nat.add_1_r; reflexivity.
    + intros [sigma [r eq]]. inversion r as [|G' A' tau z hr m]; subst.
      apply (proj2 (Sat_ext cval E phi _ eq)).
      apply Sat_cons.
      destruct (transfer_typed wg ta hr) as [a oa].
      split; [apply (proj2 (IH wg _)); exists tau; auto|].
      split; [exact oa|]. rewrite a. split; [|assumption].
      exact (IsTy_of_mem_typeU (proj2 (modelEq_sound wg ta hr))).
Qed.

Definition denoted_eq G e f A := forall rho, models_ctx G rho ->
  ok rho (toCon e) /\ ok rho (toCon f) /\ ok rho (toCon A) /\
  IsTy (den rho (toCon A)) /\
  den rho (toCon e) = den rho (toCon f) /\
  den rho (toCon e) ∈ˢ den rho (toCon A).

Theorem leanport_to_conleche {G e f A} :
  VCtxWF venv_empty U G -> VIsDefEq venv_empty U G e f A ->
  denoted_eq G e f A.
Proof.
  intros wg h rho s. destruct (proj1 (sat_model G wg rho) s) as [tau [r eq]].
  rewrite (interp_ext cval E phi (toCon e) eq),
          (interp_ext cval E phi (toCon f) eq),
          (interp_ext cval E phi (toCon A) eq),
          (WellDenoted_ext cval E phi (toCon e) eq),
          (WellDenoted_ext cval E phi (toCon f) eq),
          (WellDenoted_ext cval E phi (toCon A) eq).
  destruct (VIsDefEq_isType VEnvWF_empty wg h) as [u t].
  destruct (transfer_typed wg (VIsDefEq_refl_l h) r) as [he we].
  destruct (transfer_typed wg (VIsDefEq_refl_r h) r) as [hf wf].
  destruct (transfer_typed wg t r) as [ha wa].
  rewrite he, hf, ha. split; [exact we|]. split; [exact wf|].
  split; [exact wa|]. split.
  - exact (IsTy_of_mem_typeU (proj2 (modelEq_sound wg t r))).
  - exact (modelEq_sound wg h r).
Qed.
End Validations.

Print Assumptions sat_model.
Print Assumptions leanport_to_conleche.
