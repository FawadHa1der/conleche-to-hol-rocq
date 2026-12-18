(** Equality of proofs *without a prescribed common type* is as
    expressive as the entire typed judgment, even for closed, syntactically
    trivial identity proofs. Proof irrelevance gives the forward encoding.
    It does not grant a common type for two arbitrary terms. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratClosed StratGeneric EmptyKernel
  Injectivity Classifier Heterogeneous ConstantTruth.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.
Local Abbreviation inj := empty_injectivity.

Lemma identity_annotation {U G P Q} :
  VCtxWF E U G ->
  VIsDefEqU E U G (taut_proof P) (taut_proof Q) ->
  SortedEq E U G P Q.
Proof.
  intros wg [A eq].
  destruct (VHasType_lam_inv wf wg (VIsDefEq_refl_l eq)) as [[v hp] _].
  destruct (VHasType_lam_inv wf wg (VIsDefEq_refl_r eq)) as [[w hq] _].
  pose proof (VHasType_lam hp (@VHasType_bvar E U (P :: G) 0 _ (VLookupZero P G))) as lp.
  pose proof (VHasType_lam hq (@VHasType_bvar E U (Q :: G) 0 _ (VLookupZero Q G))) as lq.
  destruct (VIsDefEq_uniq_same wf inj wg
    (empty_align wg lp (ex_intro _ _ eq)) lq) as [u types].
  exact (proj1 (VIsDefEqU_forallE_inv wf inj wg (ex_intro _ _ types))).
Qed.

Definition certificate G T x := taut_proof (classify G T x).

Theorem certificate_exact U G H T S x y :
  VIsDefEqU E U [] (certificate G T x) (certificate H S y) <->
  matches U G H T S x y.
Proof.
  split.
  - intro h. exact (classified_parts (@identity_annotation U [] _ _ I h)).
  - intro h.
    pose proof (proj2 (classify_heterogeneous U G H T S x y) h) as eq.
    pose proof (taut_map eq) as types.
    exists (taut (classify G T x)).
    exact (VDF_proofIrrel (VIsDefEq_refl_l types)
      (taut_typed (VIsDefEq_refl_l eq))
      (VDF_defeqDF (VDF_symm types) (taut_typed (VIsDefEq_refl_r eq)))).
Qed.

Theorem certificate_iff U G T x y :
  VIsDefEqU E U [] (certificate G T x) (certificate G T y) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  rewrite certificate_exact, <- classify_exact. symmetry.
  exact (classify_heterogeneous U G G T T x y).
Qed.

Theorem certificate_valid U G T x :
  VExprWF E U [] (certificate G T x) <->
  VCtxWF E U G /\ VHasType E U G x T.
Proof. exact (certificate_iff U G T x x). Qed.

Print Assumptions identity_annotation.
Print Assumptions certificate_exact.
Print Assumptions certificate_iff.
Print Assumptions certificate_valid.
