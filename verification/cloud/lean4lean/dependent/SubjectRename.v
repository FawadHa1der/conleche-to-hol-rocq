(** Weak-head reflection for arbitrary order-preserving embeddings,
    including the embeddings obtained by intersecting two scopes.
    The untyped inverse steps are stronger than the context-indexed
    versions. Only reification back to equality uses cancellation. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas SubstTheory
  PatternConfluence.
From Joint Require Import StratChain StratEndpoints Subject SubjectHeads PointSort.
Set Implicit Arguments.
Unset Strict Implicit.

Section Head.
Context {U : nat} {G H : list VExpr} {r : VLift}.
Local Abbreviation Step := (VWHRed venv_empty U vpat_empty).
Local Abbreviation Steps := (VWHRedS venv_empty U vpat_empty).

Lemma raw_wh_unlift' {x y} :
  Step H (vlift' r x) y -> exists z, y = vlift' r z /\ Step G x z.
Proof.
  intro red. remember (vlift' r x) as t eqn:eq in red. revert x eq.
  induction red as [f g a _ ih|f a b major|A b a|p rho e m1 m2 pat]; intros x eq.
  - destruct x as [j|v|d us|p q|X Y|X Y]; cbn [vlift'] in eq; try discriminate.
    injection eq as eq; subst.
    destruct (ih p eq_refl) as [g' [-> rg]].
    exists (VApp g' q). split; [reflexivity|now apply VWHR_app].
  - contradiction (VIsMajorPremise_vpat_empty major).
  - destruct x as [j|v|d us|p q|X Y|X Y]; cbn [vlift'] in eq; try discriminate.
    destruct p as [j|v|d us|f t|X Y|X Y]; cbn [vlift'] in eq; try discriminate.
    injection eq as eq; subst.
    exists (vinst0 Y q). split; [symmetry; apply vlift'_vinst_hi|apply VWHR_beta].
  - contradiction.
Qed.

Theorem wh_star_unlift' {x y} :
  VCtxLift' r G H ->
  Steps H (vlift' r x) y -> exists z, y = vlift' r z /\ Steps G x z.
Proof.
  intros _ red. induction red as [|a b _ ih red].
  - exists x. split; [reflexivity|exact VRTC_rfl].
  - destruct ih as [f [-> h]].
    destruct (raw_wh_unlift' red) as [g [-> m]].
    exists g. split; [reflexivity|exact (VRTC_tail h m)].
Qed.

Theorem wh_sort_unlift' {x u} :
  VCtxLift' r G H -> Steps H (vlift' r x) (VSort u) -> Steps G x (VSort u).
Proof.
  intros l red. destruct (wh_star_unlift' l red) as [t [eq s]].
  destruct t; cbn [vlift'] in eq; try discriminate. now injection eq as ->.
Qed.

Theorem wh_pi_unlift' {x A B} :
  VCtxLift' r G H -> Steps H (vlift' r x) (VForallE A B) ->
  exists X Y, A = vlift' r X /\ B = vlift' (VLCons r) Y /\ Steps G x (VForallE X Y).
Proof.
  intros l red. destruct (wh_star_unlift' l red) as [t [eq s]].
  destruct t; cbn [vlift'] in eq; try discriminate.
  injection eq as -> ->. eexists; eexists; repeat split; exact s.
Qed.
End Head.

Section Sorted.
Context (pi : SortedPiCancellation venv_empty).
Context {r : VLift} {G H : list VExpr} {U : nat}.

Theorem sorted_pi_unlift' {X A B} :
  VCtxLift' r G H -> VCtxWF venv_empty U G -> VCtxWF venv_empty U H ->
  VIsType venv_empty U G X ->
  SortedEq venv_empty U H (vlift' r X) (VForallE A B) ->
  exists C D, SortedEq venv_empty U G X (VForallE C D).
Proof.
  intros l wg wh [u tx] [w eq].
  destruct (subject_pi wh (ex_intro _ _ eq)) as [M [N red]].
  destruct (wh_pi_unlift' l red) as [C [D [_ [_ smaller]]]].
  exists C, D, u. exact (subject_wh_star pi wg smaller tx).
Qed.

Theorem sorted_sort_unlift' {X u} :
  VCtxLift' r G H -> VCtxWF venv_empty U G -> VCtxWF venv_empty U H ->
  VIsType venv_empty U G X ->
  SortedEq venv_empty U H (vlift' r X) (VSort u) ->
  SortedEq venv_empty U G X (VSort u).
Proof.
  intros l wg wh [v tx] [w eq].
  destruct (subject_sort wh (ex_intro _ _ eq)) as [a [red same]].
  pose proof (subject_wh_star pi wg (wh_sort_unlift' l red) tx) as small.
  exists (VLSucc a).
  eapply VDF_trans.
  - apply VDF_symm. eapply strat_retype.
    + exact VEnvWF_empty.
    + exact StratEndpoints.strat_empty_sorts.
    + exact pi.
    + exact wg.
    + apply VHasType_sort. exact (VIsDefEq_sort_inv_r small).
    + exact (VDF_symm small).
  - apply VDF_sortDF; [exact (VIsDefEq_sort_inv_r small)|exact (VIsDefEq_sort_inv_r eq)|exact same].
Qed.
End Sorted.

Definition raw_wh_unlift_rename := @raw_wh_unlift'.
Definition wh_star_unlift_rename := @wh_star_unlift'.
Definition wh_sort_unlift_rename := @wh_sort_unlift'.
Definition wh_pi_unlift_rename := @wh_pi_unlift'.
Definition sorted_pi_unlift_rename := @sorted_pi_unlift'.
Definition sorted_sort_unlift_rename := @sorted_sort_unlift'.

Print Assumptions raw_wh_unlift_rename.
Print Assumptions wh_star_unlift_rename.
Print Assumptions wh_sort_unlift_rename.
Print Assumptions wh_pi_unlift_rename.
Print Assumptions sorted_pi_unlift_rename.
Print Assumptions sorted_sort_unlift_rename.
