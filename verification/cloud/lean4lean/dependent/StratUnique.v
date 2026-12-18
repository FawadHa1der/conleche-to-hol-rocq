(** An unconditional sort-index uniqueness result for venv_empty.
    Fixed a level valuation, use the same context witness on each side.
    The two codes for the substituted type must have equal ranks. Thus
    composable equations at sorts can be aligned before considering
    any cancellation property of products. *)
From Stdlib Require Import Relations.Relation_Operators.
From Joint Require Import StratChain SepFields.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem strat_empty_sort_unique U G A u v :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G A (VSort u) ->
  VHasType venv_empty U G A (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros wg hu hv ls. destruct (env_inhabited ls wg) as [s hs].
  pose proof (el_code (valid_type
    (sound_strong (ls := ls) (VIsDefEq_strong VEnvWF_empty wg hu)) hs)) as cu.
  pose proof (el_code (valid_type
    (sound_strong (ls := ls) (VIsDefEq_strong VEnvWF_empty wg hv)) hs)) as cv.
  exact (proj1 (pc_unique cu cv)).
Qed.

Lemma strat_empty_sort_retype U G A B u v :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G A (VSort u) ->
  VIsDefEq venv_empty U G A B (VSort v) ->
  VIsDefEq venv_empty U G A B (VSort u).
Proof.
  intros wg ha eq.
  exact (VDF_defeqDF
    (@VDF_sortDF venv_empty U G v u (VIsDefEq_sort_r VEnvWF_empty wg eq)
       (VIsDefEq_sort_r VEnvWF_empty wg ha)
       (strat_empty_sort_unique wg (VIsDefEq_refl_l eq) ha)) eq).
Qed.

Theorem strat_empty_sorted_trans U G A B C :
  VCtxWF venv_empty U G ->
  SortedEq venv_empty U G A B -> SortedEq venv_empty U G B C ->
  SortedEq venv_empty U G A C.
Proof.
  intros wg [u left] [v right]. exists u.
  exact (VDF_trans left (strat_empty_sort_retype wg (VIsDefEq_refl_r left) right)).
Qed.

Theorem strat_empty_contract U G A B :
  VCtxWF venv_empty U G ->
  clos_trans _ (SortedEq venv_empty U G) A B -> SortedEq venv_empty U G A B.
Proof.
  intros wg h. induction h; [exact H |exact (strat_empty_sorted_trans wg IHh1 IHh2)].
Qed.

Theorem strat_empty_chain_pi :
  (forall U G A B A' B', VCtxWF venv_empty U G ->
    SortedEq venv_empty U G (VForallE A B) (VForallE A' B') ->
    clos_trans _ (SortedEq venv_empty U G) A A' /\
    clos_trans _ (SortedEq venv_empty U (A :: G)) B B') ->
  SortedPiCancellation venv_empty.
Proof.
  intros chains U G A B A' B' wg h.
  destruct (chains _ _ _ _ _ _ wg h) as [dom body].
  destruct (strat_empty_contract wg dom) as [u eq].
  split; [now exists u |].
  exact (strat_empty_contract (strat_cons wg (VIsDefEq_refl_l eq)) body).
Qed.

Print Assumptions strat_empty_sort_unique.
Print Assumptions strat_empty_sort_retype.
Print Assumptions strat_empty_sorted_trans.
Print Assumptions strat_empty_contract.
Print Assumptions strat_empty_chain_pi.
