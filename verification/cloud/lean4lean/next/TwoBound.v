(** The second bounded selector equation gives a genuine cutoff, and
    the third is exactly the first failure of universe rank uniqueness
    in the two-constructor family. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratClosed StratPositive Elimination
  GenericRank ErasedRank Unbounded CollapseExact CollapseTest Spectrum
  TransferRule RankTransfer Pullback Universal Separation Overlap TwoSound.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition bounded_by (v : VLevel) n := forall ls, vlevel_eval ls v <= n.

Lemma bound_iff v n :
  bounded_by v n <-> match ceiling v with Some k => k <= n | None => False end.
Proof.
  unfold bounded_by. pose proof (ceiling_spec v) as hr. destruct (ceiling v).
  - split; [intro h; now rewrite <- (hr [])|]. intros h ls. now rewrite hr.
  - split; [|tauto]. intros h. destruct (hr (S n)) as [ls b]. specialize (h ls). lia.
Qed.

Lemma selector_two : at_number selector_env 2.
Proof.
  exists (projection_type (strat_numeral 2)).
  exact (@VIsDefEq_extra0 selector_env selector_rule selector_wf (or_introl eq_refl)).
Qed.

Lemma two_factor {E U v} :
  vlevel_wf U v -> venv_add_induct venv_empty (Elim.decl U v) = Some E ->
  bounded_by v 2 -> Factor selector_env E.
Proof.
  intros w add b. apply (@factor_erasing_rule E U v selector_rule w add selector_wf).
  apply (proj2 (projections_iff selector_wf w)).
  apply (proj1 (projections_untyped_iff selector_wf w)).
  apply (proj2 (selector_spectrum selector_wf w)).
  rewrite bound_iff in b. destruct (ceiling v) as [m|]; [|contradiction].
  exact (@downward selector_env 2 m selector_wf b selector_two).
Qed.

Lemma two_high E : VEnvWF E -> collapsed E -> forall n, at_number E n.
Proof.
  intros wf c n. apply (proj2 (projections_untyped_iff wf (strat_numeral_wf n))).
  apply (proj1 (erased_rank_iff wf (strat_numeral_wf n))).
  apply (proj1 (collapse_iff_erasure wf) c). apply strat_numeral_wf.
Qed.

Lemma two_unique {E} : Factor selector_env E -> RankUnique E.
Proof. intro h; exact (factor_rank h (@selector_rank)). Qed.

Lemma two_upper {E} : VEnvWF E -> RankUnique E -> forall n, at_number E n -> n <= 2.
Proof.
  intros wf uniq n s. destruct (le_lt_dec n 2); [assumption|].
  exfalso. exact (third_not_unique wf (@downward E n 3 wf ltac:(lia) s) uniq).
Qed.

Lemma two_proper {E} : VEnvWF E -> RankUnique E -> ~ collapsed E.
Proof.
  intros wf uniq c. pose proof (two_upper wf uniq (two_high wf c 3)). lia.
Qed.

Lemma two_sort_inv {E} (h:Pull E selector_env) U G u v :
  VCtxWF E U G -> VIsDefEqU E U G (VSort u) (VSort v) -> vlevel_equiv u v.
Proof.
  intros wg [T eq]. destruct (h _ _ _ _ _ wg eq) as [f [K [m [wk e]]]].
  rewrite ! (cm_sort m) in e. exact (selector_sort_inv wk (ex_intro _ _ e)).
Qed.

Lemma two_sort_pi {E} (h:Pull E selector_env) U G u A B :
  VCtxWF E U G -> VIsDefEqU E U G (VSort u) (VForallE A B) -> vlevel_equiv u VLZero.
Proof.
  intros wg [T eq] ls. destruct (h _ _ _ _ _ wg eq) as [f [K [m [wk e]]]].
  rewrite (cm_sort m), (cm_pi m) in e. simpl.
  destruct (Nat.eq_dec (vlevel_eval ls u) 0) as [z|nz]; [exact z|].
  exfalso. exact (@selector_sort_pi _ _ u _ _ ls wk ltac:(lia) (ex_intro _ _ e)).
Qed.

Lemma two_confusion E : VEnvWF E -> at_number E 2 -> ~ SortedHeadDisjoint E.
Proof.
  intros wf two apart.
  pose proof (VHasType_sort E 0 [] VLZero I) as z.
  pose proof (VHasType_forallE z (VHasType_sort E 0 [VSort VLZero] VLZero I)) as p.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E 0 [] (VLIMax (VLSucc VLZero) (VLSucc VLZero))
      (VLSucc VLZero) (conj I I) I (fun _ => eq_refl)) p) as pp.
  pose proof (@numeric_erasure E 2 0 wf two [] _ _ _ I
    (VHasType_sort E 0 [] (VLSucc VLZero) I) z pp) as e.
  exact (apart 0 [] _ _ _ I (ex_intro _ _ e)).
Qed.

Section History.
Context {E:VEnv} {U:nat} {v:VLevel} (w:vlevel_wf U v)
  (add:venv_add_induct venv_empty (Elim.decl U v) = Some E).
Let wf := VEnvDeclsWF_to_VEnvWF (Elim.step w add).

Lemma history_spectrum :
  match ceiling v with Some k => at_number E k | None => collapsed E end.
Proof.
  apply (proj1 (selector_spectrum wf w)).
  exact (proj2 (projections_untyped_iff wf w) (recursor_erases w add)).
Qed.

Lemma high_iff : ~ bounded_by v 2 <-> at_number E 3.
Proof.
  split.
  - intro b. rewrite bound_iff in b. pose proof history_spectrum as s.
    destruct (ceiling v) as [k|].
    + exact (@downward E k 3 wf ltac:(lia) s).
    + exact (two_high wf s 3).
  - intros s b. exact (third_not_unique wf s (two_unique (two_factor w add b))).
Qed.

Lemma bounded_dec : bounded_by v 2 \/ ~ bounded_by v 2.
Proof. rewrite bound_iff. destruct (ceiling v); lia. Qed.

Theorem rank_threshold : RankUnique E <-> bounded_by v 2.
Proof.
  split; [|intro b; exact (two_unique (two_factor w add b))].
  intros r. destruct bounded_dec as [b|h]; [assumption|].
  exfalso. exact (third_not_unique wf (proj1 high_iff h) r).
Qed.

Theorem prop_threshold W G : VCtxWF E W G ->
  (VHasType E W G (VSort VLZero) (VSort VLZero) <-> at_number E 3).
Proof.
  intro wg. split; [|intro h; exact (prop_self wf h wg)].
  intro s. apply high_iff. intro b.
  discriminate (proj2 rank_threshold b W G (VSort VLZero) VLZero (VLSucc VLZero)
    wg s (VHasType_sort E W G VLZero I) []).
Qed.

Theorem two_numeric (eq:vlevel_equiv v (strat_numeral 2)) n :
  at_number E n <-> n <= 2.
Proof.
  pose proof history_spectrum as s. rewrite (proj2 (ceiling_some v 2) eq) in s.
  assert (b:bounded_by v 2) by (intros ls; rewrite eq; reflexivity).
  split; [exact (@two_upper E wf (proj2 rank_threshold b) n)|].
  intro h. exact (@downward E 2 n wf h s).
Qed.

Theorem two_exact (eq:vlevel_equiv v (strat_numeral 2)) W u :
  vlevel_wf W u -> (equal_selectors E W u <-> bounded_by u 2).
Proof.
  intro wu. rewrite (selector_spectrum wf wu), bound_iff.
  destruct (ceiling u); [apply (two_numeric eq)|].
  assert (b:bounded_by v 2) by (intros ls; rewrite eq; reflexivity).
  split; [apply (two_proper wf (proj2 rank_threshold b))|tauto].
Qed.

Theorem two_separation (eq:vlevel_equiv v (strat_numeral 2)) :
  universal_programs E /\ ~ collapsed E /\ RankUnique E /\
  SortedSortInjectivity E /\ ~ SortedHeadDisjoint E /\ ~ SortedPiCancellation E.
Proof.
  assert (b:bounded_by v 2) by (intros ls; rewrite eq; reflexivity).
  pose proof (proj2 rank_threshold b) as uniq.
  pose proof (proj2 (two_numeric eq 2) (Nat.le_refl 2)) as two.
  pose proof (factor_pull (two_factor w add b)) as h.
  split.
  - apply (proj2 (universal_exact w add)). unfold safe_target; rewrite eq. reflexivity.
  - split; [exact (two_proper wf uniq)|]. split; [exact uniq|].
    split; [intros W G x y wg [l e]; exact (two_sort_inv h wg (ex_intro _ _ e))|].
    split; [exact (two_confusion wf two)|].
    intro pi. pose proof (@downward E 2 1 wf ltac:(lia) two) as one.
    pose proof (@numeric_erasure E 1 0 wf one [] (VSort VLZero) _ _ I
      (VHasType_sort E 0 [] VLZero I)
      (@strat_prop_product E 0 [] _ _ _ (VLSucc VLZero) I
        (VHasType_sort E 0 [] VLZero I) (strat_bottom_typed E 0 _))
      (@strat_prop_product E 0 [] _ _ _ VLZero I
        (strat_bottom_typed E 0 []) (strat_bottom_typed E 0 _))) as ee.
    destruct (@strat_probe_of_pi E pi 0 [] _ _ I ee) as [l clash].
    pose proof (VIsDefEq_refl_l clash) as x.
    pose proof (VIsDefEq_refl_r clash) as y.
    pose proof (uniq 0 [] _ _ _ I (VHasType_sort E 0 [] VLZero I) x []) as a.
    pose proof (uniq 0 [] _ _ _ I (strat_bottom_typed E 0 []) y []) as d.
    rewrite <- a in d; discriminate.
Qed.
End History.

Theorem second_bounded_history :
  exists E, VEnvDeclsWF [VDInduct (Elim.decl 0 (strat_numeral 2))] E /\
    universal_programs E /\ ~ collapsed E /\ RankUnique E /\
    ~ SortedHeadDisjoint E /\ (forall n, at_number E n <-> n <= 2).
Proof.
  destruct (exists_addInduct (Elim.declaration_wf (strat_numeral_wf 2))) as [E a].
  destruct (two_separation (strat_numeral_wf 2) a (vlevel_equiv_refl _)) as [p [q [r [_ [d _]]]]].
  exists E. exact (conj (Elim.step (strat_numeral_wf 2) a)
    (conj p (conj q (conj r (conj d (two_numeric (strat_numeral_wf 2) a (vlevel_equiv_refl _))))))).
Qed.

Print Assumptions bound_iff.
Print Assumptions selector_two.
Print Assumptions two_factor.
Print Assumptions two_high.
Print Assumptions two_unique.
Print Assumptions two_upper.
Print Assumptions two_proper.
Print Assumptions two_sort_inv.
Print Assumptions two_sort_pi.
Print Assumptions two_confusion.
Print Assumptions history_spectrum.
Print Assumptions high_iff.
Print Assumptions rank_threshold.
Print Assumptions prop_threshold.
Print Assumptions two_numeric.
Print Assumptions two_exact.
Print Assumptions two_separation.
Print Assumptions second_bounded_history.
