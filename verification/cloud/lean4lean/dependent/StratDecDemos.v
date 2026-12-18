(** The regression cases as LeanPort judgments. Here the contexts and
    raw inputs are checked, so no manual typing premises remain. *)
From Joint Require Import EquationsDecision StratDecExamples.
Import ListNotations ConversionExamples.
Local Abbreviation E := venv_empty.


Lemma demo_yes U G x y :
  contextRun runGeneral 8 U G = Some true ->
  defEqURun 8 U G x y = Some true ->
  VIsDefEqU E U G x y.
Proof.
  intros wg eq.
  exact (proj1 (defEqURun_exact (proj1 (contextRun_exact wg) eq_refl) eq) eq_refl).
Qed.

Lemma demo_no U G x y :
  contextRun runGeneral 8 U G = Some true ->
  validateTerm runGeneral 8 U G x = Some true ->
  validateTerm runGeneral 8 U G y = Some true ->
  defEqURun 8 U G x y = Some false ->
  VExprWF E U G x /\ VExprWF E U G y /\ ~ VIsDefEqU E U G x y.
Proof.
  intros wg tx ty ne. split; [exact (proj2 (proj1 (validateTerm_exact tx) eq_refl))|].
  split; [exact (proj2 (proj1 (validateTerm_exact ty) eq_refl))|].
  intro eq. discriminate (proj2 (defEqURun_exact (proj1 (contextRun_exact wg) eq_refl) ne) eq).
Qed.

Local Ltac check_yes := apply demo_yes; vm_compute; reflexivity.
Local Ltac check_no := apply demo_no; vm_compute; reflexivity.

Example conversion_dependent_eta :
  VIsDefEqU E 0 [poly] long z.
Proof. check_yes. Qed.

Example conversion_erased_spine :
  VIsDefEqU E 0 familyCtx (VApp z w) (VApp z (VBVar 2)).
Proof. check_yes. Qed.

Example conversion_unrelated_proofs :
  VExprWF E 0 unrelatedProofs z /\ VExprWF E 0 unrelatedProofs w /\
  ~ VIsDefEqU E 0 unrelatedProofs z w.
Proof. check_no. Qed.

Example conversion_distinct_spines :
  VExprWF E 0 functionCtx (VApp z w) /\ VExprWF E 0 functionCtx (VApp z (VBVar 2)) /\
  ~ VIsDefEqU E 0 functionCtx (VApp z w) (VApp z (VBVar 2)).
Proof. check_no. Qed.

Example conversion_imax_domain :
  VExprWF E 0 [prop] smallDomain /\ VExprWF E 0 [prop] largeDomain /\
  ~ VIsDefEqU E 0 [prop] smallDomain largeDomain.
Proof. check_no. Qed.

Example conversion_beta_under_pi :
  VIsDefEqU E 0 [prop] (VForallE prop (VApp idProp w)) smallDomain.
Proof. check_yes. Qed.

Example conversion_symbolic_levels :
  VIsDefEqU E 2 [] (VSort (VLIMax (VLParam 0) (VLSucc (VLParam 1))))
                   (VSort (VLMax (VLParam 0) (VLSucc (VLParam 1)))).
Proof. check_yes. Qed.

Print Assumptions conversion_dependent_eta.
Print Assumptions conversion_erased_spine.
Print Assumptions conversion_unrelated_proofs.
Print Assumptions conversion_distinct_spines.
Print Assumptions conversion_imax_domain.
Print Assumptions conversion_beta_under_pi.
Print Assumptions conversion_symbolic_levels.
