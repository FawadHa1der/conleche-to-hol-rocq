(** Compare two large eliminators rejected by the same gate.
    Both declarative histories start from the empty environment. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton SingletonStep SingletonCases SingletonBridge
  Conservative GenericProgram LabelledProgram PropSelectors MixedOrder
  Escape Spectrum Unbounded Stuck Halting.
From Joint Require HiddenSafety.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition large s :=
  [recAt s true; constructor_at s; family s].

Theorem rejected_pair n :
  attempt (2+n) Wrapped true = Reject MalformedDeclaration /\
  attempt (2+n) Hidden true = Reject MalformedDeclaration /\
  project_block (large Wrapped) = Some (proposal Wrapped true) /\
  project_block (large Hidden) = Some (proposal Hidden true).
Proof. repeat split; reflexivity. Qed.

Definition large_history s E :=
  venv_add_induct venv_empty (proposal s true) = Some E /\
  VEnvDeclsWF [VDInduct (proposal s true)] E.

Lemma exists_large s : exists E, large_history s E.
Proof.
  destruct (exists_addInduct (@valid_block s 1 (VLParam 0) (le_n 1))) as [E add].
  exists E. exact (conj add (@case_history s 1 (VLParam 0) E (le_n 1) add)).
Qed.

(** The numerical and symbolic Church-selector spectra agree at every
    well-scoped level. Yet one history is strictly stronger on pure terms. *)
Theorem separation :
  exists W H, large_history Wrapped W /\ large_history Hidden H /\
    (forall U u, vlevel_wf U u ->
      (equal_selectors W U u <-> equal_selectors H U u)) /\
    PureInclusion W H /\ ~ PureInclusion H W /\
    sound W /\ selectors H /\ identity_test H /\ labelled_programs H /\
    ~ DefEqInjectivity H /\ ~ ParallelSound H /\ ~ collapsed H /\
    VHasType H 0 [] trigger StratChain.strat_bottom /\
    VWHRed H 0 vpat_empty [] trigger stuck /\ untypable H stuck.
Proof.
  destruct (exists_large Wrapped) as [W [w wh]].
  destruct (exists_large Hidden) as [H [h hh]].
  pose proof (@single_case Wrapped 1 (VLParam 0) W (le_n 1) w eq_refl) as r.
  pose proof (@hidden_case 1 (VLParam 0) H (le_n 1) h eq_refl) as s.
  pose proof (@case_injection Wrapped 1 (VLParam 0) W (le_n 1) w) as iw.
  pose proof (@case_injection Hidden 1 (VLParam 0) H (le_n 1) h) as ih.
  destruct (@case_programs Hidden 1 (VLParam 0) H (le_n 1) h)
    as [sel [id [_ all]]].
  destruct (@case_preservation Hidden 1 (VLParam 0) H (le_n 1) h) as [_ [beta _]].
  destruct (@case_spectrum Wrapped 1 (VLParam 0) W (le_n 1) w) as [sw _].
  destruct (@case_spectrum Hidden 1 (VLParam 0) H (le_n 1) h) as [sh nc].
  destruct (@HiddenSafety.closed_failure H 1 (VLParam 0) (le_n 1) h eq_refl)
    as [ty [step no]].
  exists W,H. split; [exact (conj w wh)|]. split; [exact (conj h hh)|].
  split; [intros U u wu; rewrite (sw U u wu), (sh U u wu); reflexivity|].
  split; [exact (proj2 (mixed_order r s) I)|].
  split; [exact (proj1 (mixed_order s r))|].
  split; [exact (sound_injective (ranked_wf r) (proj2 iw eq_refl))|].
  split; [exact (proj2 sel eq_refl)|]. split; [exact (proj2 id eq_refl)|].
  split; [exact (proj2 all eq_refl)|].
  split; [rewrite ih;discriminate|]. split; [rewrite beta;discriminate|].
  exact (conj nc (conj (ty _ (StratChain.strat_bottom_typed H 0 []))
    (conj (proj1 (step vpat_empty)) no))).
Qed.

Print Assumptions rejected_pair.
Print Assumptions exists_large.
Print Assumptions separation.
