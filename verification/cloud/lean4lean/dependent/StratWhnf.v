(** Every well-typed term in the empty environment is either a proof
    or reaches a weak-head normal form by the pinned pattern-free
    reduction. This is constructive, including in open contexts with
    assumptions that need not have closed source inhabitants. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Export StratPositive.
From Joint Require Import NestNeutral NestHeads.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma strat_points ls U G :
  VCtxWF venv_empty U G -> exists s, PointSub s /\ Env ls G s s.
Proof.
  induction G as [|A G ih]; intros wg.
  - exists (fun _ => point (VSort VLZero)). split; [intro i; now exists (VSort VLZero) |exact I].
  - destruct wg as [wg [u ha]]. destruct (ih wg) as [s [ps env]].
    pose proof (valid_type
      (sound_strong (ls := ls) (VIsDefEq_strong VEnvWF_empty wg ha)) env) as D.
    exists (vsubst_cons s (point (vsubst s A))). split.
    + intros [|i]; [now exists (vsubst s A) |exact (ps i)].
    + exact (env_cons env D (el_point D)).
Qed.

Definition StratHead e :=
  (exists u, e = VSort u) \/ (exists A B, e = VForallE A B) \/
  (exists A b, e = VLam A b) \/ Neutral e.

Lemma strat_origin_head s e h : Origin s e h -> StratHead e.
Proof.
  destruct h; cbn [Origin]; intro h; unfold StratHead; auto.
  - left. now exists u.
  - destruct h as [X [Y [-> _]]]. right; left; now exists X,Y.
  - destruct h as [X [Y [-> _]]]. right; right; left; now exists X,Y.
  - contradiction.
Qed.

Definition StratComputes U G x :=
  exists e, VWHRedS venv_empty U vpat_empty G x e /\
    VWHNF venv_empty U vpat_empty G e /\ StratHead e.

Theorem strat_positive_computes U G x A u :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  ~ vlevel_equiv u VLZero ->
  StratComputes U G x.
Proof.
  intros wg tx ta nonzero.
  destruct (strat_points (repeat 1 U) wg) as [s [ps env]].
  destruct (strat_positive_run wg tx ta env nonzero) as [h run].
  destruct (recover_head ps tx wg run) as [e [steps [wh head]]].
  exists e. exact (conj steps (conj wh (strat_origin_head head))).
Qed.

Theorem strat_positive_whnf U G x A u :
  VCtxWF venv_empty U G ->
  VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort u) ->
  ~ vlevel_equiv u VLZero ->
  exists e, VWHRedS venv_empty U vpat_empty G x e /\ VWHNF venv_empty U vpat_empty G e.
Proof.
  intros wg tx ta nonzero.
  destruct (strat_positive_computes wg tx ta nonzero) as [e [steps [wh _]]].
  exists e. now split.
Qed.

Theorem strat_proof_or_whnf U G x A :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x A ->
  VHasType venv_empty U G A (VSort VLZero) \/ StratComputes U G x.
Proof.
  intros wg tx. destruct (VIsDefEq_isType VEnvWF_empty wg tx) as [u ta].
  pose proof (VIsDefEq_sort_r VEnvWF_empty wg ta) as wu.
  destruct (Nat.eq_dec (vlevel_eval (repeat 1 U) u) 0) as [zero |nonzero].
  - left. exact (VDF_defeqDF
      (@VDF_sortDF venv_empty U G u VLZero wu I (strat_rank_zero wu zero)) ta).
  - right. exact (strat_positive_computes wg tx ta (fun eq => nonzero (eq _))).
Qed.

Theorem strat_nonproof_whnf U G x A :
  VCtxWF venv_empty U G -> VHasType venv_empty U G x A ->
  ~ VHasType venv_empty U G A (VSort VLZero) -> StratComputes U G x.
Proof.
  intros wg tx np. destruct (strat_proof_or_whnf wg tx) as [p|h]; [contradiction |exact h].
Qed.

Print Assumptions strat_points.
Print Assumptions strat_positive_computes.
Print Assumptions strat_positive_whnf.
Print Assumptions strat_proof_or_whnf.
Print Assumptions strat_nonproof_whnf.
