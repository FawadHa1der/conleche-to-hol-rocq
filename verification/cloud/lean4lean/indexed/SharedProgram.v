(** A first cut crossing gives universal program typing. Head preservation
    then requires both numerical coverage and escape. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum StratClosed Unbounded GenericRank Universal
  StratChain LabelledProgram GenericProgram PropSelectors ArrowReader
  Escape ProgramEscape ProgramCollapse ConstantGraph FibreBound JoinLevel MultiDecl MultiProgram
  FlexDecl SharedDecl SharedGraph SharedLevel SharedSearch SharedBounds SharedSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Program.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma start_exact : at_number E 1 <-> crosses J rs 0.
Proof.
  unfold E. rewrite (rank_exact ok). split; [intro h; apply h; lia|].
  intros t b h. replace b with 0 by lia. exact t.
Qed.

Lemma idle : ~ crosses J rs 0 ->
  forall n v, In (n,v) rs -> follows (cut 0) (J n) v.
Proof.
  intros no n v m us.
  destruct (Nat.lt_ge_cases 0 (vlevel_eval [] (vlevel_inst us (J n)))) as [hi|lo].
  - left. exact (observes_cut hi).
  - right. intros A x y. unfold cut. apply u_thin.
    rewrite vlevel_inst_eval in lo |- *. apply Nat.nlt_ge. intro t.
    apply no. exists n,v,(map (vlevel_eval []) us). split; [exact m|now split].
Qed.

Theorem identity_exact : identity_test E <-> crosses J rs 0.
Proof.
  split.
  - intro t. destruct (crossb J K rs 0) eqn:g; [now apply (cross_spec ok)|].
    assert (no : ~ crosses J rs 0) by (intro p; apply (cross_spec ok) in p; congruence).
    exfalso. refine (@distinguish_props E (cut 0) (@image (cut 0) J K rs)
      (cut_sem 0) (@signatures _ _ _ _ ok (cut_ext 0))
      (@SharedGraph.rules _ _ _ _ ok (idle no)) _ wf t).
    split; [apply sub_refl|intros i j _ d _; exact d].
  - intro p. apply (proj1 (universal_iff_identity wf)).
    exact (selectors_program wf (first_rank_selects wf (proj2 (start_exact) p))).
Qed.

Theorem program_exact :
  (labelled_programs E <-> crosses J rs 0) /\
  (readable_programs E <-> crosses J rs 0) /\
  (selectors E <-> crosses J rs 0).
Proof.
  split; [exact (iff_trans (labelled_iff_identity wf) identity_exact)|].
  split; [exact (iff_trans (readable_iff wf) identity_exact)|].
  split.
  - intro s. apply identity_exact. exact (proj1 (universal_iff_identity wf) (selectors_program wf s)).
  - intro p. exact (first_rank_selects wf (proj2 (start_exact) p)).
Qed.

Theorem preservation : crosses J rs 0 ->
  ~ DefEqInjectivity E /\
  (HeadPreserves E <-> totalb J K rs = true) /\
  (SortedPiCancellation E <-> totalb J K rs = true) /\
  (ParallelSound E <-> totalb J K rs = true).
Proof.
  intro p. pose proof (proj2 (start_exact) p) as hit.
  pose proof (selectors_program wf (first_rank_selects wf hit)) as all.
  split.
  - intro inj. pose proof (proj1 (projections_untyped_exact wf inj (strat_numeral_wf 1))
      hit []) as bad. discriminate.
  - destruct (program_preservation wf all) as [_ [head par]].
    unfold E. rewrite head, par, (proj2 (program_cancellation wf all)), (collapse_exact ok).
    tauto.
Qed.
End Program.

Print Assumptions start_exact.
Print Assumptions idle.
Print Assumptions identity_exact.
Print Assumptions program_exact.
Print Assumptions preservation.
