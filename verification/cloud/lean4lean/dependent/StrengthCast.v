(** One raw conversion suffices for exact checking at a prescribed
    type. The left-hand redex inserts the annotation T. Its inversion
    recovers the annotation even if the derivation changed the domain
    of the identity function by conversion. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition test_type (T : VExpr) := VLam T (VBVar 0).
Definition annotate_term (T x : VExpr) := VApp (test_type T) x.

Lemma annotation_beta {E U G T x} :
  VHasType E U G x T -> VIsDefEq E U G (annotate_term T x) x T.
Proof.
  intro tx. pose proof (VDF_beta (VDF_bvar (VLookupZero T G)) tx) as h.
  change (vinst0 (VBVar 0) x) with (vliftN 0 0 x) in h.
  rewrite vliftN_zero, vinst0_vlift in h. exact h.
Qed.

Section Annotation.
Context {E U G} (wf : VEnvWF E) (inj : DefEqInjectivity E)
  (wg : VCtxWF E U G).

Lemma annotation_type {T} :
  VIsDefEqU E U G (test_type T) (test_type T) <-> VIsType E U G T.
Proof.
  split.
  - intros [S h]. exact (proj1 (VHasType_lam_inv wf wg h)).
  - intros [u t]. exists (VForallE T (vlift T)).
    exact (VHasType_lam t (VDF_bvar (VLookupZero T G))).
Qed.

Lemma annotation_inv {T x} :
  VExprWF E U G (annotate_term T x) -> VHasType E U G x T.
Proof.
  intros [S h]. destruct (VHasType_app_inv wf wg h) as [A [B [hf tx]]].
  destruct (VHasType_lam_inv wf wg hf) as [[u ht] _].
  pose proof (VHasType_lam ht (VDF_bvar (VLookupZero T G))) as ti.
  destruct (VIsDefEqU_forallE_inv wf inj wg (VIsDefEq_uniqU wf inj wg hf ti))
    as [[v dom] _]. exact (VDF_defeqDF dom tx).
Qed.

Theorem annotation_eq {T x y} :
  VIsDefEqU E U G (annotate_term T x) y <-> VIsDefEq E U G x y T.
Proof.
  split.
  - intros [S h]. pose proof (annotation_inv (ex_intro _ S (VIsDefEq_refl_l h))) as tx.
    exact (VIsDefEq_trans_l wf inj wg (VDF_symm (annotation_beta tx)) h).
  - intro h. exists T. exact (VDF_trans (annotation_beta (VIsDefEq_refl_l h)) h).
Qed.

Corollary annotation_check {T x} :
  VIsDefEqU E U G (annotate_term T x) x <-> VHasType E U G x T.
Proof. exact annotation_eq. Qed.
End Annotation.

Print Assumptions annotation_beta.
Print Assumptions annotation_type.
Print Assumptions annotation_inv.
Print Assumptions annotation_eq.
Print Assumptions annotation_check.
