(** A one-step test of subject reduction. In an S(1) theory every
    already typed expression can be wrapped in a proof of any proposition.
    The reduct of this wrapper at a generic sort detects full collapse. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StrengthClosed
  EliminationWitness Spectrum Universal CollapseExact Unbounded CollapseTest.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition wrap x := VApp witness x.
Definition generic := VSort (VLParam 0).

Theorem unwrap E U pat G x :
  VWHRed E U pat G (wrap x) x.
Proof.
  pose proof (@VWHR_beta E U pat G strat_bottom (VBVar 0) x) as h.
  change (VWHRed E U pat G (wrap x) (vliftN 0 0 x)) in h.
  now rewrite vliftN_zero in h.
Qed.

Theorem wrap_proof E U G x A P :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G ->
  VHasType E U G x A -> VHasType E U G P (VSort VLZero) ->
  VHasType E U G (wrap x) P.
Proof.
  intros wf one wg tx tp.
  destruct (VIsDefEq_isType wf wg tx) as [u ta].
  pose proof (strat_prop_product (VIsDefEq_sort_r wf wg ta) ta
    (VIsDefEq_weak A (VEnvWF_closed wf) tp)) as arrow.
  pose proof (VIsDefEq_weak0 G (VEnvWF_closed wf) (@VHasType_instL E 0 U [] [] _ _ (Forall_nil _) (positive_witness wf one))) as tid.
  pose proof (VHasType_app (prop_cast wf one wg (strat_bottom_typed E U G) arrow tid) tx) as h.
  now rewrite vinst0_vlift in h.
Qed.

(** An equality at bottom cannot directly be used for conversion.
    Peel the generic sort typing to recover the path from some sort to
    bottom, then transport the proof equality back along that path. *)
Theorem bottom_sort_test E : VEnvWF E ->
  (VHasType E 1 [] generic strat_bottom <-> collapsed E).
Proof.
  intro wf. split.
  - intro h. pose proof (@VHasType_instL E 1 1 [VLZero] [] _ _
      (Forall_cons VLZero I (Forall_nil _)) h) as low.
    pose proof (@VHasType_instL E 1 1 [VLSucc (VLParam 0)] [] _ _
      ltac:(constructor;[exact (Nat.lt_0_succ 0)|constructor]) h) as high.
    pose proof (VDF_proofIrrel (strat_bottom_typed E 1 []) high low) as eq.
    destruct (@peel_cast E 1 [] generic strat_bottom wf I
      (proj1 (VIsDefEqStrong_hasType' (@VIsDefEq_strong E 1 [] _ _ _ wf I h))))
      as [T [core path]].
    unfold generic in core. inversion core; subst.
    apply (proj1 (sort_test wf)).
    exact (VDF_defeqDF (cast_apply (cast_reverse path) eq)
      (VHasType_sort E 1 [] (VLParam 0) (Nat.lt_0_succ 0))).
  - intro c. apply (proj2 (c 1 [] _ _ _ I)). cbn. repeat split; lia.
Qed.

Definition ParallelSound E :=
  forall U G x y T, VCtxWF E U G -> VParRed x y ->
    VHasType E U G x T -> VIsDefEq E U G x y T.

Definition HeadPreserves E :=
  forall U G x y T, VCtxWF E U G -> VWHRed E U vpat_empty G x y ->
    VHasType E U G x T -> VHasType E U G y T.

Definition ProbePreserves E :=
  VHasType E 1 [] (wrap generic) strat_bottom ->
  VHasType E 1 [] generic strat_bottom.

Lemma parallel_head E : ParallelSound E -> HeadPreserves E.
Proof.
  intros all U G x y T wg r t. exact (VIsDefEq_refl_r (all U G x y T wg
    (proj1 (VParRedT_vpat_empty_iff _ _ _ _ _) (VWHRed_parRed r)) t)).
Qed.

Lemma head_probe E : HeadPreserves E -> ProbePreserves E.
Proof. intro h. exact (h 1 [] _ _ _ I (unwrap E 1 vpat_empty [] generic)). Qed.

Theorem generic_wrap E : VEnvWF E -> at_number E 1 ->
  VHasType E 1 [] (wrap generic) strat_bottom.
Proof.
  intros wf one. exact (@wrap_proof E 1 [] _ _ _ wf one I
    (VHasType_sort E 1 [] (VLParam 0) (Nat.lt_0_succ 0)) (strat_bottom_typed E 1 [])).
Qed.

Lemma legal_subst E U x a d :
  Legal E U d a -> forall k, Legal E U (S (k + d)) x ->
  Legal E U (k + d) (vinst x a k).
Proof.
  intro ha. induction x; intros k h; cbn in *; try assumption.
  - unfold vinstVar. destruct (n <? k) eqn:lt.
    + apply Nat.ltb_lt in lt. cbn. lia.
    + destruct (n =? k) eqn:same.
      * apply (proj2 (@legal_lift E U k 0 d a (Nat.le_0_l d))). exact ha.
      * apply Nat.ltb_ge in lt. apply Nat.eqb_neq in same. cbn. lia.
  - split; [apply IHx1|apply IHx2]; tauto.
  - split; [apply IHx1|apply (IHx2 (S k))]; tauto.
  - split; [apply IHx1|apply (IHx2 (S k))]; tauto.
Qed.

Lemma legal_parallel E U x y :
  VParRed x y -> forall d, Legal E U d x -> Legal E U d y.
Proof.
  induction 1; intros d h; cbn in *; try assumption;
    destruct h as [p q]; try (split; auto).
  exact (@legal_subst E U _ _ d (IHVParRed2 _ q) 0 (IHVParRed1 _ (proj2 p))).
Qed.

Theorem collapse_parallel E : collapsed E -> ParallelSound E.
Proof.
  intros c U G x y T wg red tx.
  destruct (proj1 (c U G x x T wg) tx) as [lx [_ lt]].
  exact (proj2 (c U G x y T wg) (conj lx (conj (legal_parallel red lx) lt))).
Qed.

Theorem probe_collapse E :
  VEnvWF E -> at_number E 1 -> (ProbePreserves E <-> collapsed E).
Proof.
  intros wf one. split.
  - intro p. exact (proj1 (bottom_sort_test wf) (p (generic_wrap wf one))).
  - intro c. exact (head_probe (parallel_head (collapse_parallel c))).
Qed.

Print Assumptions unwrap.
Print Assumptions wrap_proof.
Print Assumptions bottom_sort_test.
Print Assumptions parallel_head.
Print Assumptions head_probe.
Print Assumptions generic_wrap.
Print Assumptions legal_subst.
Print Assumptions legal_parallel.
Print Assumptions collapse_parallel.
Print Assumptions probe_collapse.
