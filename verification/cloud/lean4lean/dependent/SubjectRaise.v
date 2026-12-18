(** Substitutions in a context extended by an arbitrary telescope. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas SubstTheory.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition raiseSub (D : list VExpr) (s : VSubst) : VSubst :=
  fun i => vliftN (length D) 0 (s i).

Lemma raiseSub_eq D s x :
  vsubst (raiseSub D s) x = vliftN (length D) 0 (vsubst s x).
Proof.
  rewrite <- vlift'_consN_skipN, vlift'_vsubst.
  apply vsubst_ext. intro i. unfold raiseSub, vsubst_lift_r.
  now rewrite vlift'_consN_skipN.
Qed.

Lemma raiseSub_under D s x :
  vsubst (vsubst_lift (raiseSub D s)) x =
  vliftN (length D) 1 (vsubst (vsubst_lift s) x).
Proof.
  rewrite <- vlift'_consN_skipN, vlift'_vsubst.
  apply vsubst_ext. intros [|i]; [reflexivity|].
  unfold vsubst_lift_r, vsubst_lift, raiseSub. rewrite vlift'_consN_skipN.
  symmetry. exact (@vliftN_comm (s i) (length D) 1 0 0 (le_n _)).
Qed.

Lemma raiseSub_inst D s x a :
  vinst0 (vliftN (length D) 1 (vsubst (vsubst_lift s) x)) a =
  vsubst (vsubst_cons (raiseSub D s) a) x.
Proof. now rewrite <- raiseSub_under, vinst_vlift_cons. Qed.

Theorem raiseSub_wf D {U G s t L} :
  VCtxSubstEq venv_empty U G s t L ->
  VCtxSubstEq venv_empty U (D ++ G) (raiseSub D s) (raiseSub D t) L.
Proof.
  induction 1 as [s t|s t M A u prev ih ty eq].
  - constructor.
  - eapply VCtxSubstEq_cons; [exact ih|exact ty|].
    change (vsubst_tail (raiseSub D s)) with (raiseSub D (vsubst_tail s)).
    rewrite raiseSub_eq.
    exact (VIsDefEq_weakN (VEnvWF_closed VEnvWF_empty) eq
             (@VCtxLiftN_zero (length D) D G eq_refl)).
Qed.

Print Assumptions raiseSub_eq.
Print Assumptions raiseSub_under.
Print Assumptions raiseSub_inst.
Print Assumptions raiseSub_wf.
