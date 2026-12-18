(** Positive-rank terms compute. For a product, test the function at
    the distinguished point of its domain and descend to the fibre.
    The fibre rank stays positive even for a domain at a larger rank.
    A terminating run on an application forces one on its operator.
    No choice of an inhabitant in the source calculus is required. *)
From Joint Require Export StratSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_pc_wh ls tab k A R :
  PCode ls tab k A R -> exists h, Wh A h.
Proof. intros pc. destruct pc; eauto. Qed.

Lemma strat_wh_fun f x h :
  Wh (VApp f x) h -> exists h', Wh f h'.
Proof. intros w. inversion w; subst; eauto. Qed.

Theorem strat_pc_positive ls k A R :
  code ls k A R -> k <> 0 -> forall t t', R t t' -> exists h, Wh t h.
Proof.
  intros pc. induction pc as
    [A u T w ext
    |A u T w ext per p
    |P A B T w c ih ext
    |P A B i j R F T w d ihd c ihc ext per p];
    intros pos t t' r.
  - exists HAtomPoint. exact (proj1 (proj1 (ext _ _) r pos)).
  - pose proof (proj1 (ext _ _) r) as lower.
    exact (strat_pc_wh (el_code lower)).
  - contradiction.
  - pose proof (pc_point d) as pt.
    pose proof (proj1 (ext _ _) r _ _ pt) as applied.
    destruct (ihc _ pt (Nat.neq_succ_0 j) _ _ applied) as [h wh].
    exact (strat_wh_fun wh).
Qed.

Theorem strat_wh_run U G x A u ls s :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  Env ls G s s -> vlevel_eval ls u <> 0 ->
  exists h, Wh (vsubst s x) h.
Proof.
  intros wg tx ta env pos.
  pose proof (sound_strong (ls := ls) (VIsDefEq_strong VEnvWF_empty wg tx)) as sx.
  pose proof (sound_strong (ls := ls) (VIsDefEq_strong VEnvWF_empty wg ta)) as sa.
  exact (strat_pc_positive (el_code (valid_type sa env)) pos (proj1 (sx _ _ env))).
Qed.

(** One valuation decides whether a well-scoped level is identically zero.
    This constructively finds a positive valuation when it is not. *)
Lemma strat_rank_zero U u :
  vlevel_wf U u -> vlevel_eval (repeat 1 U) u = 0 -> vlevel_equiv u VLZero.
Proof.
  induction u as [|u ih|u hu v hv|u hu v hv|i]; cbn [vlevel_wf vlevel_eval].
  - intros _ _. apply vlevel_equiv_refl.
  - discriminate 2.
  - intros [wu wv] z ls. cbn [vlevel_eval].
    rewrite (hu wu ltac:(lia) ls), (hv wv ltac:(lia) ls). reflexivity.
  - intros [wu wv] z ls. cbn [vlevel_eval].
    assert (zero : vlevel_eval (repeat 1 U) v = 0).
    { destruct (vlevel_eval (repeat 1 U) v); [reflexivity |].
      unfold vlevel_imax_nat in z; lia. }
    now rewrite (hv wv zero ls).
  - intros hi z. rewrite nth_repeat_lt in z by assumption. discriminate.
Qed.

Theorem strat_positive_run U G x A u s :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  Env (repeat 1 U) G s s -> ~ vlevel_equiv u VLZero ->
  exists h, Wh (vsubst s x) h.
Proof.
  intros wg tx ta env nonzero. apply (strat_wh_run wg tx ta env).
  intro z. exact (nonzero (strat_rank_zero (VIsDefEq_sort_r VEnvWF_empty wg ta) z)).
Qed.

Print Assumptions strat_pc_positive.
Print Assumptions strat_wh_run.
Print Assumptions strat_rank_zero.
Print Assumptions strat_positive_run.
