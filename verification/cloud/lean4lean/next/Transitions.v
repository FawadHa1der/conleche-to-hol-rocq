(** Four separate failure thresholds in one family of environments.
    In the totally collapsed case cancellation returns, for a purely
    syntactic reason. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratPositive StratClosed StrengthClosed
  Elimination ErasedRank Spectrum Unbounded CollapseExact GenericRank Universal
  SafeBeta Escape Preservation Separation RankTransfer TransferRule
  TwoBound SparseSpectrum SortPath SortSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem collapse_pi E : collapsed E -> SortedPiCancellation E.
Proof.
  intros all U G A B C D wg [u eq].
  destruct (proj1 (all _ _ _ _ _ wg) eq) as [[a b] [[c d] _]].
  assert (g:VCtxWF E U (A::G)).
  { split; [exact wg|]. exists VLZero. apply (proj2 (all _ _ _ _ _ wg)).
    exact (conj a (conj a I)). }
  split; exists VLZero.
  - apply (proj2 (all _ _ _ _ _ wg)). exact (conj a (conj c I)).
  - apply (proj2 (all _ _ _ _ _ g)). exact (conj b (conj d I)).
Qed.

Lemma finite_pi E n :
  VEnvWF E -> detects E n -> at_number E 1 -> ~ SortedPiCancellation E.
Proof.
  intros wf det one pi.
  pose proof (strat_numeral_wf n) as w.
  pose proof (@numeric_erasure E 1 0 wf one [] (VSort VLZero) _ _ I
    (VHasType_sort E 0 [] VLZero I)
    (@strat_prop_product E 0 [] _ _ _ (VLSucc (strat_numeral n)) w
        (VHasType_sort E 0 [] _ w) (strat_bottom_typed E 0 _))
    (@strat_prop_product E 0 [] _ _ _ (VLSucc (VLSucc (strat_numeral n))) w
        (VHasType_sort E 0 [] (VLSucc (strat_numeral n)) w) (strat_bottom_typed E 0 _))) as probe.
  destruct (@strat_probe_of_pi E pi 0 [] _ _ I probe) as [u e].
  destruct (det 0 [] _ _ I (cast_edge e)) as [eq|[a _]].
  - specialize (eq []). cbn in eq. lia.
  - specialize (a []). rewrite strat_numeral_eval in a. lia.
Qed.

Section History.
Context {E:VEnv} {W:nat} {v:VLevel} (w:vlevel_wf W v)
  (add:venv_add_induct venv_empty (Elim.decl W v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Lemma threshold k : ~ at_number E (S k) <-> bounded_by v k.
Proof.
  rewrite bound_iff. destruct (ceiling v) as [n|] eqn:c.
  - rewrite (finite_exact w add c). lia.
  - split; [intro h; exact (h (two_high wf (proj2 (collapse_ceiling w add) c) _))|tauto].
Qed.

Theorem injectivity_threshold : DefEqInjectivity E <-> bounded_by v 0.
Proof.
  rewrite <- (safe_target_exact w add), bound_iff. unfold safe_target.
  pose proof (ceiling_spec v) as h. destruct (ceiling v) as [n|] eqn:c.
  - rewrite h, Nat.eqb_eq; lia.
  - split; [|tauto]. rewrite Nat.eqb_eq. intro z.
    pose proof (strat_rank_zero w z) as eq.
    destruct (h 1) as [ls hi]. rewrite eq in hi. exact (Nat.nle_succ_0 _ hi).
Qed.

Theorem heads_threshold : SortedHeadDisjoint E <-> bounded_by v 1.
Proof.
  split.
  - intro d. apply threshold. intro s. exact (two_confusion wf s d).
  - intro b. rewrite bound_iff in b. destruct (ceiling v) as [[|[|n]]|] eqn:c; try lia.
    + assert (z : bounded_by v 0) by (rewrite bound_iff, c; reflexivity).
      exact (proj1 (proj2 (proj2 (proj1 (injectivity_iff_constant wf)
        (proj2 injectivity_threshold z))))).
    + exact (proj1 (proj2 (proj2 (proj2 (proj2
        (bounded_separation w add (proj1 (ceiling_some v 1) c))))))).
Qed.

Theorem sorts_threshold : SortedSortInjectivity E <-> bounded_by v 3.
Proof.
  split.
  - intro d. apply threshold. intro s. exact (fourth_not_injective wf s d).
  - intro b. exact (injective_below_four wf (detects_history w add b) (Nat.le_refl _)).
Qed.

Theorem products_threshold :
  SortedPiCancellation E <-> ceiling v = Some 0 \/ ceiling v = None.
Proof.
  assert (zero : ceiling v = Some 0 -> DefEqInjectivity E).
  { intro c. apply injectivity_threshold. rewrite bound_iff, c. reflexivity. }
  split.
  - intro pi. destruct (ceiling v) as [[|n]|] eqn:c; [now left| |now right].
    exfalso. destruct (finite_detection w add c) as [det s].
    exact (finite_pi wf det (@downward E (S n) 1 wf ltac:(lia) s) pi).
  - intros [c|c].
    + exact (proj1 (proj2 (proj1 (injectivity_iff_constant wf) (zero c)))).
    + exact (collapse_pi (proj2 (collapse_ceiling w add) c)).
Qed.

Theorem product_preservation :
  SortedPiCancellation E <-> HeadPreserves E.
Proof. now rewrite products_threshold, (preservation_decision w add). Qed.

Theorem four_tests :
  (DefEqInjectivity E <-> ~ at_number E 1) /\
  (SortedHeadDisjoint E <-> ~ at_number E 2) /\
  (RankUnique E <-> ~ at_number E 3) /\
  (SortedSortInjectivity E <-> ~ at_number E 4).
Proof.
  rewrite !threshold. exact (conj injectivity_threshold
    (conj heads_threshold (conj (rank_threshold w add) sorts_threshold))).
Qed.
End History.

Print Assumptions collapse_pi.
Print Assumptions finite_pi.
Print Assumptions threshold.
Print Assumptions injectivity_threshold.
Print Assumptions heads_threshold.
Print Assumptions sorts_threshold.
Print Assumptions products_threshold.
Print Assumptions product_preservation.
Print Assumptions four_tests.
