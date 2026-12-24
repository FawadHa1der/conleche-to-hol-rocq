(** In this family the open identity test, propositional selection
    and S(1) agree exactly. A rank-zero cut separates a proposition
    variable from the canonical product type of the identity. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StrengthClosed PureMoreTrace
  GenericRank Spectrum Unbounded StratClosed Universal GenericProgram PropSelectors
  LabelledProgram Escape ProgramEscape ProgramCollapse ConstantGraph FibreBound
  JoinLevel MultiDecl MultiTransfer MultiGraph MultiSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation prop := (VSort VLZero).

Lemma distinguish_props E sorts constants :
  Graph.Hierarchy sorts -> ConstantGraph.signature sorts constants E ->
  ConstantGraph.rules sorts constants E -> El (sorts VLZero) (D (U 0 0)) ->
  VEnvWF E -> ~ identity_test E.
Proof.
  intros sem sig rules large wf test.
  pose proof (@strat_cons E 0 [] _ _ I (VHasType_sort E 0 [] VLZero I)) as wg.
  pose proof (identity_path wf wg test) as path.
  set (s := push (fun _ _ => False) (D (U 0 0))).
  assert (g : ConstantGraph.Env sorts constants [prop] s) by exact (conj I large).
  assert (respect : forall A B, cast_path E 0 [prop] A B ->
    eqv (ConstantGraph.denote sorts constants s A) (ConstantGraph.denote sorts constants s B)).
  { induction 1 as [A B l e|A B C _ ih _ jh].
    - exact (proj1 (ConstantGraph.sound sem sig rules e g)).
    - exact (eqv_trans ih jh). }
  exact (proj2 (respect _ _ path atom) (or_introl (conj eq_refl eq_refl))).
Qed.

Definition begins rs := exists v, In v (levels rs) /\ starts v.
Section Criteria.
Context {rs:list entry} (ok:valid rs).
Let E := world rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma start_one : begins rs -> at_number E 1.
Proof.
  intros [v [m pos]]. apply (downward wf pos).
  apply in_map_iff in m. destruct m as [[n u] [<- mem]]. exact (step ok mem (at_zero wf)).
Qed.

Theorem identity_exact : identity_test E <-> begins rs.
Proof.
  split.
  - intro t. destruct (Nat.eq_dec (vlevel_eval [0] (peak rs)) 0) as [z|nz].
    + exfalso. refine (@distinguish_props E (cut 0) (@image (cut 0) rs)
        (cut_sem 0) (@signatures _ _ ok (cut_ext 0)) (@MultiGraph.rules _ _ ok _) _ wf t).
      * intros v m. apply cut_tracks. exact (Nat.le_trans _ _ _ (member_le 0 m)
          (Nat.eq_le_incl _ _ z)).
      * split; [apply sub_refl|intros i j _ d _; exact d].
    + apply (proj1 (combined_starts _)). unfold starts, peak in *. lia.
  - intro p. apply (proj1 (universal_iff_identity wf)).
    exact (selectors_program wf (first_rank_selects wf (start_one p))).
Qed.

Theorem labelled_exact : labelled_programs E <-> begins rs.
Proof. rewrite (@labelled_iff_identity E wf). exact identity_exact. Qed.

Theorem selectors_exact : selectors E <-> begins rs.
Proof.
  split.
  - intro s. apply identity_exact. exact (proj1 (universal_iff_identity wf) (selectors_program wf s)).
  - intro h. exact (first_rank_selects wf (start_one h)).
Qed.

Theorem one_exact : at_number E 1 <-> begins rs.
Proof. split; [intro s;apply selectors_exact;exact (first_rank_selects wf s)|exact start_one]. Qed.

Theorem breaks_preservation : begins rs ->
  ~ DefEqInjectivity E /\ ~ SortedPiCancellation E /\ ~ HeadPreserves E.
Proof.
  intro pos. pose proof (start_one pos) as one.
  pose proof (selectors_program wf (first_rank_selects wf one)) as all.
  split.
  - intro inj. pose proof (proj1 (projections_untyped_exact wf inj (strat_numeral_wf 1))
      one []) as bad. discriminate.
  - unfold E. rewrite (proj2 (program_cancellation wf all)),
      (proj1 (proj2 (program_preservation wf all))).
    exact (conj (not_total ok) (not_total ok)).
Qed.
End Criteria.

Print Assumptions distinguish_props.
Print Assumptions start_one.
Print Assumptions identity_exact.
Print Assumptions labelled_exact.
Print Assumptions selectors_exact.
Print Assumptions one_exact.
Print Assumptions breaks_preservation.
