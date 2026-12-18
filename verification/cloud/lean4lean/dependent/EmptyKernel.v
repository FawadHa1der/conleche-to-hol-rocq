(** Unconditional results in the exact empty environment of LeanPort.
    [empty_three_fields] is the product of the first and third fields
    with the unmodified stratified second field. The fourth field is
    isolated explicitly below. *)
From LeanPort Require Import PatternConfluence InjectivityPreservation.
From Joint Require Import SepCancel DepthForcesSorts StratEndpoints StratReduction
  PullFields StrengthClosed RecoverCut RecoverTyping.

Theorem empty_three_fields :
  SortFields venv_empty /\ DepthPiField venv_empty.
Proof. exact (conj empty_sort_fields (@strat_pi_inversion _ VEnvWF_empty strat_empty_sorts empty_sorted_pi)). Qed.

Theorem empty_unique {U G e A B} :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G e A -> VHasType venv_empty U G e B ->
  SortedEq venv_empty U G A B.
Proof.
  exact (@strat_unique _ _ _ _ _ _ VEnvWF_empty strat_empty_sorts empty_sorted_pi).
Qed.

Theorem empty_align {U G x y A} :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A -> VIsDefEqU venv_empty U G x y ->
  VIsDefEq venv_empty U G x y A.
Proof. exact (@align_eq empty_sorted_pi U G x y A). Qed.

Theorem empty_one_test :
  DefEqInjectivity venv_empty <-> constant_bottom_faithful venv_empty.
Proof.
  rewrite (injectivity_iff_constant VEnvWF_empty).
  pose proof strat_empty_sorts. pose proof empty_sorted_pi.
  pose proof strat_empty_apart. tauto.
Qed.

Theorem empty_only_typed :
  DefEqInjectivity venv_empty <-> DownAt.
Proof.
  split; [|exact (down_at_suffices empty_sorted_pi)].
  intros inj U n k G H x y T wg wh w _ _ eq.
  exact (proj1 (defeq_weakN_iff inj wh w) eq).
Qed.

Theorem pure_one_test :
  (forall E, VEnvPureWF E -> DefEqInjectivity E) <->
    constant_bottom_faithful venv_empty.
Proof.
  rewrite <- empty_one_test. split.
  - intro all. exact (all venv_empty VEP_empty).
  - intros root E pure. exact (VEnvPureWF_DefEqInjectivity root pure).
Qed.

Print Assumptions empty_three_fields.
Print Assumptions empty_unique.
Print Assumptions empty_align.
Print Assumptions empty_one_test.
Print Assumptions empty_only_typed.
Print Assumptions pure_one_test.
