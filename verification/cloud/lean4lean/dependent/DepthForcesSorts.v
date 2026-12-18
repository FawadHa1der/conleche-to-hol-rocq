(** Field 2 of LeanPort.DefEqInjectivity already entails field 1.
    Only the depth-one tests on nondependent products with domain Prop
    and a single sort as codomain are needed. *)
From Stdlib Require Import List Arith.PeanoNat.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence.
From Joint Require Import StratChain StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition DepthPiField (E : VEnv) : Prop :=
  forall U G A B A' B' V V' n n',
    VCtxWF E U G ->
    VIsDefEqU E U G (VForallE A B) (VForallE A' B') ->
    VHasTypeStratified E U G (VForallE A B) V true n ->
    VHasTypeStratified E U G (VForallE A' B') V' true n' ->
    (exists u, VIsDefEq E U G A A' (VSort u) /\
       VHasTypeStratified E U G A (VSort u) true n) /\
    (exists u, VIsDefEq E U (A :: G) B B' (VSort u) /\
       VHasTypeStratified E U (A :: G) B (VSort u) true n /\
       VHasTypeStratified E U (A' :: G) B' (VSort u) true n').

Lemma core_sort_level E U G u T n :
  VHasTypeStratified E U G (VSort u) T false n ->
  exists l, T = VSort (VLSucc l) /\ vlevel_equiv u l.
Proof. intro h. inversion h; subst. eexists; split; [reflexivity|eassumption]. Qed.

Lemma depth_zero_level E U G u T :
  VHasTypeStratified E U G (VSort u) T true 0 ->
  exists l, T = VSort (VLSucc l) /\ vlevel_equiv u l.
Proof.
  intro h. inversion h; subst. eapply core_sort_level; eassumption.
Qed.

(** No claim about deeper derivations. At depth 1 a conversion must
    present both old and new types at the same sort already at depth 0. *)
Lemma depth_one_level E U G u v :
  VHasTypeStratified E U G (VSort u) (VSort v) true 1 ->
  vlevel_equiv (VLSucc u) v.
Proof.
  intro h.
  inversion h as [| | | | | | G0 e T n core | G0 e M T w n hw eq tm tt x]; subst.
  - destruct (core_sort_level core) as [l [a b]]. inversion a; subst.
    now apply vlevel_succ_congr.
  - destruct (depth_zero_level x) as [l [-> hl]].
    destruct (depth_zero_level tm) as [i [ei hi]].
    destruct (depth_zero_level tt) as [j [ej hj]].
    inversion ei; inversion ej; subst.
    intro ls. cbn in *. specialize (hi ls). specialize (hj ls). specialize (hl ls).
    cbn in hi. congruence.
Qed.

Lemma depth_one_product E U G u :
  vlevel_wf U u ->
  VHasTypeStratified E U G (VForallE (VSort VLZero) (VSort u))
    (VSort (VLIMax (VLSucc VLZero) (VLSucc u))) true 1.
Proof.
  intro wu. apply VHTSt_base. apply VHTSt_forallE.
  - exact I.
  - exact wu.
  - apply VHTSt_base. apply VHTSt_sort'; [exact I|exact I|apply vlevel_equiv_refl].
  - apply VHTSt_base. apply VHTSt_sort'; [exact wu|exact wu|apply vlevel_equiv_refl].
Qed.

(** A type chain leaving a literal sort may be traversed backwards
    without knowing any injectivity, even when the other endpoint is
    arbitrary. No retyping at an externally prescribed universe is used. *)
Lemma expose_sort E U G u T b :
  VHasTypeStrong E U G (VSort u) T b ->
  forall x, VIsDefEq E U G (VSort u) x T ->
  exists w, VIsDefEq E U G (VSort u) x (VSort w).
Proof.
  intro h. remember (VSort u) as e eqn:he in h.
  induction h; try discriminate; intros x eq.
  - eexists. exact eq.
  - exact (IHh he x eq).
  - apply (IHh3 he x).
    exact (VDF_defeqDF (VDF_symm (VIsDefEqStrong_defeq H0)) eq).
Qed.

Theorem depth_pi_forces_sorts E :
  VEnvWF E -> DepthPiField E ->
  forall U G u v, VCtxWF E U G ->
    VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v.
Proof.
  intros wf pi U G u v wg [T h].
  pose proof (VIsDefEq_sort_inv_l h) as wu.
  pose proof (VIsDefEq_sort_inv_l (VDF_symm h)) as wv.
  destruct (expose_sort (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg h))) h)
    as [w eq].
  pose proof (VIsDefEq_weak (VSort VLZero) (VEnvWF_closed wf) eq) as under.
  pose proof (@VDF_forallEDF E U G _ _ _ _ _ w
    (@VHasType_sort E U G VLZero I) under) as lifted.
  destruct (proj2 (pi _ _ _ _ _ _ _ _ _ _ wg (ex_intro _ _ lifted)
    (@depth_one_product E U G u wu) (@depth_one_product E U G v wv)))
    as [s [_ [su sv]]].
  intro ls. pose proof (depth_one_level su ls) as eu.
  pose proof (depth_one_level sv ls) as ev. cbn in eu, ev. congruence.
Qed.

Theorem depth_pi_exact E :
  VEnvWF E ->
  (DepthPiField E <->
   (forall U G A B A' B', VCtxWF E U G ->
      VIsDefEqU E U G (VForallE A B) (VForallE A' B') ->
      (exists u, VIsDefEq E U G A A' (VSort u)) /\
      (exists v, VIsDefEq E U (A :: G) B B' (VSort v))) /\
   (forall U G u v, VCtxWF E U G ->
      VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v)).
Proof.
  intro wf. split.
  - intro pi. split; [|exact (depth_pi_forces_sorts wf pi)].
    intros U G A B A' B' wg [T eq].
    destruct (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg eq)) as [t t'].
    destruct (VHasTypeStrong_stratify t) as [n d].
    destruct (VHasTypeStrong_stratify t') as [m d'].
    destruct (pi _ _ _ _ _ _ _ _ _ _ wg (ex_intro _ _ eq) d d')
      as [[u [a _]] [v [b _]]].
    split; [now exists u|now exists v].
  - intros [pi sorts].
    assert (s : SortedSortInjectivity E).
    { intros U G u v wg [w h]. exact (sorts _ _ _ _ wg (ex_intro _ _ h)). }
    assert (p : SortedPiCancellation E).
    { intros U G A B A' B' wg [w h]. exact (pi _ _ _ _ _ _ wg (ex_intro _ _ h)). }
    exact (@strat_pi_inversion E wf s p).
Qed.

Print Assumptions depth_zero_level.
Print Assumptions depth_one_level.
Print Assumptions expose_sort.
Print Assumptions depth_pi_forces_sorts.
Print Assumptions depth_pi_exact.
