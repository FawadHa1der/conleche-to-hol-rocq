(** Classify all three declarative shapes at arbitrary motive levels.
    Only one target per shape will actually be generated. *)
From Stdlib Require Import List Bool Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Singleton StratChain StratReduction StratPositive StratClosed ErasedRank EliminationWitness
  Spectrum Unbounded GenericRank Escape SafeBeta Reduction Universal
  GenericProgram LabelledProgram ProgramEscape ProgramCollapse PropSelectors
  IndexedDecl IndexedHistory IndexedExtension HiddenDecl HiddenCollapse HiddenGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition block_at s U v :=
  match s with
  | Hidden => HiddenDecl.decl U v
  | Direct => IndexedDecl.decl false U v
  | Wrapped => IndexedDecl.decl true U v
  end.
Definition safe s U v := indexed s || safe_target U v.

Lemma valid_block s U v : vlevel_wf U v ->
  VInductDeclWF venv_empty (block_at s U v).
Proof.
  intro w. destruct s; [exact (HiddenDecl.declaration_wf w)| |];
    exact (IndexedHistory.declaration_wf _ w).
Qed.

Lemma injection_excludes E :
  VEnvWF E -> DefEqInjectivity E -> ~ universal_programs E.
Proof.
  intros wf inj all. exact (@witness_forbidden E 0 wf inj
    (all 0 [] identity strat_bottom I (le_n 1) (strat_bottom_typed E 0 []))).
Qed.

Lemma no_first_exact E : VEnvWF E -> ~ at_number E 1 ->
  forall W u, vlevel_wf W u -> (equal_selectors E W u <-> vlevel_equiv u VLZero).
Proof.
  intros wf no W u wu. split.
  - intro eq. apply (strat_rank_zero wu). destruct (vlevel_eval (repeat 1 W) u) eqn:a;
      [reflexivity|]. exfalso. apply no. apply (proj1 (first_positive wf)).
    exists W,u. split; [exact wu|]. split; [|exact eq].
    intro z. rewrite z in a. discriminate.
  - intro z. apply (proj2 (projections_untyped_iff wf wu)). exact (@erased_zero E W _ z).
Qed.

Lemma no_first_collapse E : VEnvWF E -> ~ at_number E 1 -> ~ collapsed E.
Proof.
  intros wf no c. apply no.
  apply (proj2 (projections_untyped_iff wf (strat_numeral_wf 1))).
  apply (proj1 (erased_rank_iff wf (strat_numeral_wf 1))).
  exact (proj1 (collapse_iff_erasure wf) c 0 _ (strat_numeral_wf 1)).
Qed.

Section Cases.
Context {s:shape} {U:nat} {v:VLevel} {E:VEnv}
  (w:vlevel_wf U v) (add:venv_add_induct venv_empty (block_at s U v) = Some E).

Theorem case_history : VEnvDeclsWF [VDInduct (block_at s U v)] E.
Proof.
  eapply VEnvDeclsWF_decl; [exact (@VDeclWF_induct _ _ _ (valid_block s w) add)|constructor].
Qed.
Lemma case_wf : VEnvWF E.
Proof. exact (VEnvDeclsWF_to_VEnvWF case_history). Qed.
Local Abbreviation wf := case_wf.

Theorem case_injection : DefEqInjectivity E <-> safe s U v = true.
Proof.
  destruct s.
  - exact (injectivity_exact w add).
  - split; [reflexivity|intro;exact (indexed_injective w add)].
  - split; [reflexivity|intro;exact (indexed_injective w add)].
Qed.

Lemma case_no_one : ~ at_number E 1.
Proof.
  pose proof wf as we. destruct s; [exact (no_one add)| |];
    intro one; exact (injection_excludes we (indexed_injective w add) (render_prop we one)).
Qed.

Theorem case_spectrum :
  (forall W u, vlevel_wf W u -> (equal_selectors E W u <-> vlevel_equiv u VLZero)) /\
  ~ collapsed E.
Proof. exact (conj (no_first_exact wf case_no_one) (no_first_collapse wf case_no_one)). Qed.

Lemma case_selectors : safe s U v = false -> selectors E.
Proof.
  pose proof wf as we. destruct s; try discriminate. intro bad.
  apply (proj2 (prop_selector_test we)). exact (unsafe_props w add bad).
Qed.

Theorem case_programs : (selectors E <-> safe s U v = false) /\
  (identity_test E <-> safe s U v = false) /\
  (universal_programs E <-> safe s U v = false) /\
  (labelled_programs E <-> safe s U v = false).
Proof.
  rewrite (labelled_iff_universal wf), <- (universal_iff_identity wf).
  assert (back : universal_programs E -> safe s U v = false).
  { intro all. destruct (safe s U v) eqn:ok; [|reflexivity].
    exfalso. exact (injection_excludes wf (proj2 case_injection ok) all). }
  pose proof (selectors_program wf). pose proof case_selectors. tauto.
Qed.

Theorem case_preservation :
  (SortedPiCancellation E <-> safe s U v = true) /\
  (ParallelSound E <-> safe s U v = true) /\
  (HeadPreserves E <-> safe s U v = true).
Proof.
  destruct (safe s U v) eqn:ok.
  - pose proof (proj2 case_injection ok) as inj.
    pose proof (@safe_beta E wf inj) as beta.
    pose proof (parallel_head beta) as head.
    pose proof (proj1 (proj2 (proj1 (strat_injectivity_iff wf) inj))). tauto.
  - pose proof (selectors_program wf (case_selectors ok)) as all.
    destruct (program_preservation wf all) as [_ [head beta]].
    rewrite (proj2 (program_cancellation wf all)), beta, head.
    pose proof (proj2 case_spectrum). intuition discriminate.
Qed.
End Cases.

Print Assumptions valid_block.
Print Assumptions injection_excludes.
Print Assumptions no_first_exact.
Print Assumptions no_first_collapse.
Print Assumptions case_history.
Print Assumptions case_wf.
Print Assumptions case_injection.
Print Assumptions case_no_one.
Print Assumptions case_spectrum.
Print Assumptions case_selectors.
Print Assumptions case_programs.
Print Assumptions case_preservation.
