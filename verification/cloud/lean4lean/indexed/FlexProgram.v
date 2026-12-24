(** Crossing rank one suffices for universal typing. Once this holds,
    variation in an extra parameter is exactly what separates failures
    of head preservation from preservation by total collapse. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum StratClosed Unbounded GenericRank Universal
  StratChain LabelledProgram GenericProgram PropSelectors ArrowReader
  Escape ProgramEscape ProgramCollapse ConstantGraph FibreBound JoinLevel MultiDecl MultiProgram
  FlexDecl FlexGraph FlexBounds FlexSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Program.
Context {K:width} {rs:list entry} (ok:valid K rs).
Let E := world K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Theorem identity_exact : identity_test E <-> starts (peak K rs).
Proof.
  split.
  - intro t. destruct (lt_dec 0 (vlevel_eval [0] (peak K rs))) as [pos|idle]; [exact pos|].
    exfalso. refine (@distinguish_props E (cut 0) (@image (cut 0) K rs)
      (cut_sem 0) (@signatures _ _ _ ok (cut_ext 0))
      (@FlexGraph.rules _ _ _ ok (idle_all ok idle)) _ wf t).
    split; [apply sub_refl|intros i j _ d _; exact d].
  - intro p. apply (proj1 (universal_iff_identity wf)).
    exact (selectors_program wf (first_rank_selects wf (proj2 (start_exact ok) p))).
Qed.

Theorem program_exact :
  (labelled_programs E <-> starts (peak K rs)) /\
  (readable_programs E <-> starts (peak K rs)) /\
  (selectors E <-> starts (peak K rs)).
Proof.
  split; [exact (iff_trans (labelled_iff_identity wf) identity_exact)|].
  split; [exact (iff_trans (readable_iff wf) identity_exact)|].
  split.
  - intro s. apply identity_exact. exact (proj1 (universal_iff_identity wf) (selectors_program wf s)).
  - intro p. exact (first_rank_selects wf (proj2 (start_exact ok) p)).
Qed.

Theorem preservation : starts (peak K rs) ->
  ~ DefEqInjectivity E /\
  (HeadPreserves E <-> release K rs) /\
  (SortedPiCancellation E <-> release K rs) /\
  (ParallelSound E <-> release K rs).
Proof.
  intro p. pose proof (proj2 (start_exact ok) p) as hit.
  pose proof (selectors_program wf (first_rank_selects wf hit)) as all.
  split.
  - intro inj. pose proof (proj1 (projections_untyped_exact wf inj (strat_numeral_wf 1))
      hit []) as bad. discriminate.
  - destruct (program_preservation wf all) as [_ [head par]].
    unfold E. rewrite head, par, (proj2 (program_cancellation wf all)), (collapse_exact ok).
    unfold total. tauto.
Qed.
End Program.

Print Assumptions identity_exact.
Print Assumptions program_exact.
Print Assumptions preservation.
