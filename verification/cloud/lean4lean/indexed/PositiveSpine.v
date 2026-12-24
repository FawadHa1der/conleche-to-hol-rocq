(** Independent sources of bounded and unbounded work. The same
    one-sweep equality can require arbitrarily many predecessor steps
    in LeanPort at an open local. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy Declarations.
From Joint Require Import ExposeChecks ConvertSweep PositiveCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition env := initial.
Definition local := push_binding empty_context Universe None.
Definition X := EBVar 0.
Definition idTy := lam Universe X.
Fixpoint boxes j :=
  match j with 0 => X | S i => EApp idTy (boxes i) end.
Definition see k := whnf_core_method (checker k env []) true local.
Definition check_pair k j := defeq_method (checker k env []) local X (boxes (S j)).
Definition certify k j := route NormalReduction k env [] local X (boxes (S j)).

Lemma open_head n j : see (S n) (boxes (S j)) = see n (boxes j).
Proof. destruct n;reflexivity. Qed.

Lemma head_exact k j :
  see k (boxes j) = if S j <=? k then Accept X else Decline OutOfFuel.
Proof.
  revert k. induction j;intros [|k];try reflexivity.
  rewrite open_head. apply IHj.
Qed.

Lemma one_sweep j : sweep env [] (boxes j) = X.
Proof.
  induction j;[reflexivity|].
  cbn [boxes idTy sweep]. rewrite IHj. reflexivity.
Qed.

Lemma semantic j b :
  meet 0 env [] X (boxes (S j)) = false /\
  meet (S b) env [] X (boxes (S j)) = true.
Proof.
  split;[reflexivity|].
  change (meet b env [] X (sweep env [] (boxes (S j))) = true). rewrite one_sweep. destruct b;reflexivity.
Qed.

Lemma cohere n j : core_proof_irrel (inference_only (checker (S (S n)) env []))
    (S (S n)) local X (boxes (S j)) = Accept None.
Proof. reflexivity. Qed.

Theorem measured k j :
  certify k j = (j + 3 <=? k).
Proof.
  destruct k as [|[|[|n]]].
  - symmetry. change ((j+3 <=? 0) = false). apply Nat.leb_gt. lia.
  - symmetry. change ((j+3 <=? 1) = false). apply Nat.leb_gt. lia.
  - symmetry. change ((j+3 <=? 2) = false). apply Nat.leb_gt. lia.
  - set (rec := inference_only (checker (S (S n)) env [])).
  change (match core_proof_irrel rec (S (S n)) local X (boxes (S j)) with
      | Accept None => match see (S (S n)) (boxes (S j)) with
                       | Accept y => core_alpha_eq X y | _ => false end
      | _ => false end = (j+3 <=? S (S (S n)))).
  unfold rec. rewrite cohere,head_exact.
  destruct (Nat.leb_spec (S (S j)) (S (S n))), (Nat.leb_spec (j+3) (S (S (S n))));
    try lia;reflexivity.
Qed.

(** The public method has the same cutoff. In particular a sweep
    witness by itself says nothing about success at fixed fuel. *)
Theorem exact_method k j : check_pair k j =
  if j+3 <=? k then Accept true else Decline OutOfFuel.
Proof.
  destruct (j+3 <=? k) eqn:lt.
  - rewrite <- measured in lt. exact (route_ok lt).
  - apply Nat.leb_gt in lt. destruct k as [|[|[|n]]];try reflexivity.
    set (rec := inference_only (checker (S (S n)) env [])).
    change (defeq_step (checker (S (S n)) env []) (S (S n)) env [] local X (boxes (S j))
      = Decline OutOfFuel).
    assert (quick : core_quick rec (S (S n)) local X (boxes (S j)) = Accept None)
      by reflexivity.
    assert (shortcut : core_true_shortcut rec env local X (boxes (S j)) = Accept false)
      by reflexivity.
    assert (head : whnf_core_method rec true local X = Accept X) by reflexivity.
    assert (fail : whnf_core_method rec true local (boxes (S j)) = Decline OutOfFuel).
    { change (see (S (S n)) (boxes (S j)) = Decline OutOfFuel). rewrite head_exact.
      destruct (Nat.leb_spec (S (S j)) (S (S n)));[lia|reflexivity]. }
    unfold defeq_step. cbv zeta. fold rec. rewrite quick. cbn [Syntax.bind].
    rewrite shortcut. cbn [Syntax.bind]. unfold rec. rewrite cohere. fold rec.
    cbn [Syntax.bind]. rewrite head. cbn [Syntax.bind]. now rewrite fail.
Qed.

Print Assumptions open_head.
Print Assumptions head_exact.
Print Assumptions one_sweep.
Print Assumptions semantic.
Print Assumptions cohere.
Print Assumptions measured.
Print Assumptions exact_method.
