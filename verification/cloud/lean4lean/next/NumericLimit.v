(** All finite levels satisfy the selector equation in one finite
    well-formed environment, yet the equation with a free variable
    fails. The constant and both equations are checked semantically
    for all their level instances. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Spectrum Unbounded CollapseTest
  SparseGraph SparseUniverse MarkedEval ConstantGraph Promote Eventual PromoteGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition op v := K (L v) (L (VLSucc v)).
Definition interpret (_ : name) (us : list VLevel) := op (hd VLZero us).

Lemma op_congr u v : vlevel_equiv u v -> op u = op v.
Proof. intro h. unfold op, L. cbn [classify]. now rewrite (classify_eq h). Qed.

Theorem signature_valid : ConstantGraph.signature L interpret E.
Proof.
  intros W a ci us vs lookup _ _ len eq s.
  destruct (proj1 (Promote.lookup a ci) lookup) as [-> ->].
  destruct us as [|u [|p us]]; try discriminate.
  inversion eq as [|x y l k h tail]; subst. split.
  - unfold interpret. cbn [hd]. rewrite (op_congr h). exact (eqv_refl _).
  - exact (K_el (L u) (L (VLSucc u))).
Qed.

Lemma equation i v : i = 0 \/ i = 1 ->
  forall G, ConstantGraph.Valid L interpret G
    (vinstL [v] (vdf_lhs (rule i))) (vinstL [v] (vdf_rhs (rule i)))
    (vinstL [v] (vdf_type (rule i))).
Proof.
  intros [-> | ->] G s g.
  - pose proof (@K_right (L v) (L (VLSucc v)) (next_step v)) as eq.
    split; [exact eq|]. eapply El_congr; [exact (eqv_refl _)|exact (eqv_sym eq)|].
    exact (Q_el (L (VLSucc v))).
  - pose proof (@K_left (L v) (L (VLSucc v)) (next_step v)) as eq.
    split; [exact eq|]. eapply El_congr; [exact (eqv_refl _)|exact (eqv_sym eq)|].
    exact (P_el (L (VLSucc v))).
Qed.

Theorem rules_valid : ConstantGraph.rules L interpret E.
Proof.
  intros W G df ks h _ len. apply Promote.rules in h.
  destruct h as [-> | ->]; destruct ks as [|v [|t ks]]; try discriminate;
    apply equation; auto.
Qed.

Theorem symbolic_fails : ~ equal_selectors E 1 (VLParam 0).
Proof.
  intro eq. exact (@PQ_apart 0 (ConstantGraph.closed_eq hierarchy signature_valid rules_valid eq)).
Qed.

Theorem incomplete : ~ collapsed E.
Proof.
  intro all. apply symbolic_fails.
  apply (proj2 (@selector_spectrum E 1 (VLParam 0) wf (Nat.lt_0_succ 0))). exact all.
Qed.

Theorem only_numerical W v : vlevel_wf W v ->
  (equal_selectors E W v <-> exists n, ceiling v = Some n).
Proof.
  intro w. rewrite (selector_spectrum wf w).
  destruct (ceiling v) as [n|].
  - split; [intros; now exists n|intros; exact (all_numbers n)].
  - split; [intro h; exfalso; exact (incomplete h)|intros [k h]; discriminate].
Qed.

Theorem numerical_limit :
  exists F, VEnvWF F /\ (forall k, at_number F k) /\ ~ collapsed F.
Proof. exists E. exact (conj wf (conj all_numbers incomplete)). Qed.

Print Assumptions op_congr.
Print Assumptions signature_valid.
Print Assumptions equation.
Print Assumptions rules_valid.
Print Assumptions symbolic_fails.
Print Assumptions incomplete.
Print Assumptions only_numerical.
Print Assumptions numerical_limit.
