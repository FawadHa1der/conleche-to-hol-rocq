(** Complete sort judgments at all shared levels, including the
    numerical limit and the case of full symbolic collapse. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed StrengthClosed Spectrum SortPath
  Unbounded CollapseExact MultiDecl MultiMark MultiSort FlexDecl
  SharedDecl SharedLevel SharedSearch SharedBounds SharedSpectrum SharedContext CutView.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition related E u v :=
  collapsed E \/ exists n, at_number E n /\ link n u v.

Lemma relate_path E W G u v : VEnvWF E -> VCtxWF E W G ->
  vlevel_wf W u -> vlevel_wf W v ->
  related E u v -> cast_path E W G (VSort u) (VSort v).
Proof.
  intros wf wg wu wv [all|[n [a b]]].
  - apply cast_edge with (u:=VLZero).
    apply (proj2 (all W G _ _ _ wg)). exact (conj wu (conj wv I)).
  - exact (link_path wf a wg wu wv b).
Qed.

Lemma relate_eq E W G u v : VEnvWF E -> VCtxWF E W G ->
  vlevel_wf W u -> vlevel_wf W v ->
  related E (VLSucc u) (VLSucc v) ->
  VIsDefEq E W G (VSort u) (VSort v) (VSort (VLSucc u)).
Proof.
  intros wf wg wu wv [all|[n [a b]]].
  - apply (proj2 (all W G _ _ _ wg)). exact (conj wu (conj wv wu)).
  - exact (link_eq wf a wg wu wv b).
Qed.

Section Sorts.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma cutoff_cases :
  (exists b, at_number E b /\ ~ crosses J rs b /\ detects E b) \/
  ((forall n, at_number E n) /\ ~ escapes J rs) \/ collapsed E.
Proof.
  destruct (first_failure ok (S (limit rs))) as [low|[b [_ [no hit]]]].
  2: { left. exists b. exact (conj hit (conj no (finite_detection ok no))). }
  assert (all : forall b, crosses J rs b).
  { intro b. destruct (Nat.le_gt_cases b (limit rs)); [apply low;lia|].
    apply persistent;[lia|apply low;lia]. }
  right. destruct (escapeb J K rs) eqn:e.
  - right. apply (total ok). exact (conj all (proj1 (escape_spec ok) e)).
  - left. split.
    + intro n. apply (rank_exact ok). auto.
    + intro h. apply (escape_spec ok) in h. congruence.
Qed.

Theorem sort_injective :
  SortedSortInjectivity E <-> ~ at_number E 4.
Proof.
  split; [intros inj s; exact (fourth_not_injective wf s inj)|].
  intro no. destruct (first_failure ok 4) as [low|[b [lt [miss _]]]].
  - exfalso. exact (no (proj2 (rank_exact ok 4) low)).
  - exact (injective_below_four wf (finite_detection ok miss) ltac:(lia)).
Qed.

Context {W:nat} {G:list VExpr} (wg:VCtxWF E W G).

Lemma path_bound u v : cast_path E W G (VSort u) (VSort v) -> related E u v.
Proof.
  intro path. destruct cutoff_cases as [[b [h [_ det]]]|[[all no]|c]].
  - right. exists b. exact (conj h (det W G u v wg path)).
  - destruct (limit_bound (limit_detection ok no path)) as [n h].
    right. exists n. exact (conj (all n) h).
  - now left.
Qed.

Theorem sort_paths u v : vlevel_wf W u -> vlevel_wf W v ->
  (cast_path E W G (VSort u) (VSort v) <-> related E u v).
Proof. intros wu wv. split;[apply path_bound|exact (relate_path wf wg wu wv)]. Qed.

Theorem sort_types u v : vlevel_wf W u -> vlevel_wf W v ->
  (VHasType E W G (VSort u) (VSort v) <-> related E (VLSucc u) v).
Proof.
  intros wu wv. rewrite <- (@sort_paths (VLSucc u) v wu wv).
  split; [apply (sort_path wf wg)|]. intro p. exact (cast_apply p (VHasType_sort E W G u wu)).
Qed.

Lemma common_sort_bound u v T : VHasType E W G (VSort u) T ->
  VHasType E W G (VSort v) T -> related E (VLSucc u) (VLSucc v).
Proof.
  intros x y. exact (path_bound (cast_join (sort_path wf wg x) (cast_reverse (sort_path wf wg y)))).
Qed.

Theorem sort_equalities u v : vlevel_wf W u -> vlevel_wf W v ->
  (VIsDefEqU E W G (VSort u) (VSort v) <-> related E (VLSucc u) (VLSucc v)).
Proof.
  intros wu wv. split.
  - intros [T e]. exact (common_sort_bound (VIsDefEq_refl_l e) (VIsDefEq_refl_r e)).
  - intro h. eexists. exact (relate_eq wf wg wu wv h).
Qed.

Theorem sort_joint u v T :
  VIsDefEq E W G (VSort u) (VSort v) T <->
    VHasType E W G (VSort u) T /\ VHasType E W G (VSort v) T.
Proof.
  split; [intro h; exact (conj (VIsDefEq_refl_l h) (VIsDefEq_refl_r h))|].
  intros [x y]. exact (cast_apply (sort_path wf wg x)
    (relate_eq wf wg (VIsDefEq_sort_inv_l x) (VIsDefEq_sort_inv_l y) (common_sort_bound x y))).
Qed.
End Sorts.

Print Assumptions relate_path.
Print Assumptions relate_eq.
Print Assumptions cutoff_cases.
Print Assumptions sort_injective.
Print Assumptions path_bound.
Print Assumptions sort_paths.
Print Assumptions sort_types.
Print Assumptions common_sort_bound.
Print Assumptions sort_equalities.
Print Assumptions sort_joint.
