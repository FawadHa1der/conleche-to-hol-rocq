(** At motive rank one a closed proof can reduce to a closed normal
    form without any type. Neither term uses a constant or parameter.
    The operator's domain is changed by conversion before application. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StrengthClosed Elimination
  Spectrum Reduction Universal RankTransfer Separation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition stuck := VApp (VSort VLZero) (VSort VLZero).
Definition trigger :=
  VApp (VLam strat_bottom (VApp (VBVar 0) (VBVar 0))) (VSort VLZero).

(** The argument need only have some type. It need not be a function. *)
Theorem duplicate_typed E U G x A P :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G ->
  VHasType E U G x A -> VHasType E U G P (VSort VLZero) ->
  VHasType E U G (VApp (render dup) x) P.
Proof.
  intros wf one wg tx tp. destruct (VIsDefEq_isType wf wg tx) as [u ta].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg ta) ta
    (VIsDefEq_weak A (VEnvWF_closed wf) tp)) as arrow.
  pose proof (render_prop (t:=dup) wf one wg (conj (le_n 1) (le_n 1)) arrow) as f.
  pose proof (VHasType_app f tx) as ty. now rewrite vinst0_vlift in ty.
Qed.

Theorem duplicate_fire E U pat G x :
  VWHRed E U pat G (VApp (render dup) x) (VApp x x).
Proof.
  pose proof (@VWHR_beta E U pat G strat_bottom (VApp (VBVar 0) (VBVar 0)) x) as h.
  change (VWHRed E U pat G (VApp (render dup) x)
    (VApp (vliftN 0 0 x) (vliftN 0 0 x))) in h. now rewrite vliftN_zero in h.
Qed.

Theorem trigger_typed E :
  VEnvWF E -> at_number E 1 -> VHasType E 0 [] trigger strat_bottom.
Proof.
  intros wf one. exact (@duplicate_typed E 0 [] _ _ _ wf one I
    (VHasType_sort E 0 [] VLZero I) (strat_bottom_typed E 0 [])).
Qed.

Theorem fire E pat : VWHRed E 0 pat [] trigger stuck.
Proof. exact (duplicate_fire E 0 pat [] (VSort VLZero)). Qed.

(** Compress conversions at different ranks by comparing the two
    typings of each intermediate type. No product cancellation is used. *)
Lemma rank_cast E U G A B :
  VEnvWF E -> RankUnique E -> VCtxWF E U G ->
  cast_path E U G A B -> SortedEq E U G A B.
Proof.
  intros wf ranks wg path. induction path as [X Y u h|X Y Z _ [u a] _ [v b]].
  - exists u. exact h.
  - pose proof (ranks U G Y u v wg (VIsDefEq_refl_r a) (VIsDefEq_refl_l b)) as same.
    exists v. exact (VDF_trans (VDF_defeqDF (@VDF_sortDF E U G u v
      (VIsDefEq_sort_r wf wg a) (VIsDefEq_sort_r wf wg b) same) a) b).
Qed.

Theorem sort_app_untyped E U G u x T :
  VEnvWF E -> RankUnique E -> SortedHeadDisjoint E -> VCtxWF E U G ->
  ~ VHasType E U G (VApp (VSort u) x) T.
Proof.
  intros wf ranks apart wg tx.
  destruct (VHasType_app_inv wf wg tx) as [A [B [ts _]]].
  destruct (peel_cast wf wg
    (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg ts)))) as [S [core path]].
  inversion core; subst.
  exact (apart U G _ A B wg (rank_cast wf ranks wg path)).
Qed.

Theorem stuck_untyped E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  vlevel_equiv v (VLSucc VLZero) -> forall T, ~ VHasType E 0 [] stuck T.
Proof.
  intros w add ev T.
  destruct (bounded_separation w add ev) as [_ [_ [ranks [_ [apart _]]]]].
  exact (@sort_app_untyped E 0 [] VLZero (VSort VLZero) T
    (VEnvDeclsWF_to_VEnvWF (Elim.step w add)) ranks apart I).
Qed.

Theorem stuck_normal E U pat G : VWHNF E U pat G stuck.
Proof.
  intros y h. inversion h as [f g x r|f x z major r| |p a e ls m _ pm _]; subst.
  - exact (VWHNF_sort r).
  - exact (VWHNF_sort r).
  - destruct p; cbn in pm; [contradiction| |].
    + destruct pm as [s _]. eapply VPatternMatches_not_sort; exact s.
    + destruct pm as [_ s]. eapply VPatternMatches_not_sort; exact s.
Qed.

Print Assumptions duplicate_typed.
Print Assumptions duplicate_fire.
Print Assumptions trigger_typed.
Print Assumptions fire.
Print Assumptions rank_cast.
Print Assumptions sort_app_untyped.
Print Assumptions stuck_untyped.
Print Assumptions stuck_normal.
