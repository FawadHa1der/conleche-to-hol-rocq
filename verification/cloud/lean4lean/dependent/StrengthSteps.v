(** Consequences of existential equality used in finite comparison.
    The two sorts and the product laws are sufficient here. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import NestNeutral NestSpine StratChain StratReduction
  StratEndpoints StratPositive SepFields Subject SubjectSpine
  StrengthReduction StrengthClosed StrengthNorm StrengthBounds StrengthCompare.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Section Steps.
Variable pi : SortedPiCancellation E.
Local Abbreviation retype := (strat_retype VEnvWF_empty strat_empty_sorts pi).
Local Abbreviation uniq := (strat_unique VEnvWF_empty strat_empty_sorts pi).

Lemma compare_proof_l {U G x y P} :
  VCtxWF E U G -> VIsDefEqU E U G x y ->
  VHasType E U G P (VSort VLZero) -> VHasType E U G x P ->
  Compare U G x y.
Proof.
  intros wg [T h] tp tx. exact (c_proof tp tx (VIsDefEq_refl_r (retype wg tx h))).
Qed.

Lemma compare_proof_r {U G x y P} :
  VCtxWF E U G -> VIsDefEqU E U G x y ->
  VHasType E U G P (VSort VLZero) -> VHasType E U G y P ->
  Compare U G x y.
Proof.
  intros wg [T h] tp ty. exact (c_proof tp (VIsDefEq_refl_r (retype wg ty (VDF_symm h))) ty).
Qed.

Lemma compare_reduced {U G x y p q} :
  VCtxWF E U G -> VIsDefEqU E U G x y ->
  VWHRedS E U vpat_empty G x p -> VWHRedS E U vpat_empty G y q ->
  VIsDefEqU E U G p q.
Proof.
  intros wg [T h] r s.
  exists T. exact (VDF_trans (VDF_symm (subject_wh_star pi wg r (VIsDefEq_refl_l h)))
    (VDF_trans h (subject_wh_star pi wg s (VIsDefEq_refl_r h)))).
Qed.

Lemma compare_products {U G A B C D} :
  VCtxWF E U G -> VIsDefEqU E U G (VForallE A B) (VForallE C D) ->
  SortedEq E U G A C /\ SortedEq E U (A :: G) B D.
Proof.
  intros wg h. exact (@pi _ _ _ _ _ _ wg
    (strat_cast_pi VEnvWF_empty strat_empty_sorts pi wg h)).
Qed.

Lemma lambda_domain {U G A B C D} :
  VCtxWF E U G -> VIsDefEqU E U G (VLam A B) (VLam C D) ->
  SortedEq E U G A C.
Proof.
  intros wg [T h].
  destruct (VHasType_lam_inv VEnvWF_empty wg (VIsDefEq_refl_l h))
    as [[u ta] [V tb]].
  destruct (VHasType_lam_inv VEnvWF_empty wg (VIsDefEq_refl_r h))
    as [[v tc] [W td]].
  pose proof (retype wg (VHasType_lam ta tb) h) as hx.
  exact (proj1 (@pi _ _ _ _ _ _ wg
    (uniq wg (VIsDefEq_refl_r hx) (VHasType_lam tc td)))).
Qed.

Lemma lambda_components {U G A B C D} :
  VCtxWF E U G -> VIsDefEqU E U G (VLam A B) (VLam C D) ->
  SortedEq E U G A C /\ VIsDefEqU E U (A :: G) B D.
Proof.
  intros wg h. destruct (lambda_domain wg h) as [u dom].
  split; [now exists u|]. destruct h as [T h].
  destruct (VHasType_lam_inv VEnvWF_empty wg (VIsDefEq_refl_r h))
    as [_ [W td]].
  pose proof (VDF_lamDF (VDF_symm dom) td) as eq.
  pose proof (VDF_trans h (retype wg (VIsDefEq_refl_r h) eq)) as same.
  exact (proj2 (lambda_reflect VEnvWF_empty (pi_implies_cast_fibers VEnvWF_empty pi)
    wg (ex_intro _ _ same))).
Qed.

Lemma lambda_against {U G A b y} :
  VCtxWF E U G -> VIsDefEqU E U G (VLam A b) y ->
  VCtxWF E U (A :: G) /\ VIsDefEqU E U (A :: G) b (fresh_apply y).
Proof.
  intros wg [T h].
  destruct (VHasType_lam_inv VEnvWF_empty wg (VIsDefEq_refl_l h))
    as [[u ta] [B tb]].
  pose proof (retype wg (VHasType_lam ta tb) h) as eq.
  pose proof (VDF_trans eq (VDF_symm (VDF_eta (VIsDefEq_refl_r eq)))) as same.
  exact (lambda_reflect VEnvWF_empty (pi_implies_cast_fibers VEnvWF_empty pi)
    wg (ex_intro _ _ same)).
Qed.
End Steps.

Lemma compare_spine_or_proof {U G x y} :
  ContextSpineInversion ->
  VCtxWF E U G -> VIsDefEqU E U G x y -> Neutral x -> Neutral y ->
  Compare U G x y \/ EnlargedSpine U G x y.
Proof.
  intros spine wg [T eq] nx ny.
  destruct (VIsDefEq_isType VEnvWF_empty wg eq) as [u ta].
  destruct (Nat.eq_dec (vlevel_eval (repeat 1 U) u) 0) as [z|nz].
  - left. pose proof (VIsDefEq_sort_r VEnvWF_empty wg ta) as wu.
    pose proof (@VDF_sortDF E U G u VLZero wu I (strat_rank_zero wu z)) as change.
    exact (c_proof (VDF_defeqDF change ta) (VIsDefEq_refl_l eq) (VIsDefEq_refl_r eq)).
  - right. exact (spine U G x y T u wg (VIsDefEq_refl_l eq) ta
      (fun e => nz (e _)) (ex_intro _ _ eq) nx ny).
Qed.

Print Assumptions compare_reduced.
Print Assumptions lambda_components.
Print Assumptions lambda_against.
Print Assumptions compare_spine_or_proof.
