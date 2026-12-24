(** Retain at most two original recursors with both of their equations.
    The smaller block has the same entire selector spectrum. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Numerical LimitDecl LimitTelescope
  FibreLevel FibreSpectrum JoinLevel MultiDecl MultiSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma restrict_valid rs ss : valid rs -> incl ss rs ->
  NoDup (map fst ss) -> valid ss.
Proof.
  intros [fresh good] sub diff. split.
  - pose proof (incl_map fst sub) as less. rewrite !NoDup_cons_iff in fresh |- *.
    cbn [In] in fresh |- *. unfold incl in less. firstorder.
  - rewrite Forall_forall in good |- *. intros v h. exact (good v (incl_map snd sub v h)).
Qed.

Lemma named_distinct rs : valid rs -> NoDup (map fst rs).
Proof. intros [d _]. rewrite !NoDup_cons_iff in d. tauto. Qed.

Theorem pair_suffices rs : valid rs -> exists ss,
  incl ss rs /\ length ss <= 2 /\ valid ss /\
  VEnvDeclsWF [VDInduct (block ss)] (world ss) /\
  (forall W u, vlevel_wf W u ->
    (equal_selectors (world ss) W u <-> equal_selectors (world rs) W u)) /\
  (numerical (world ss) <-> numerical (world rs)).
Proof.
  intro ok. destruct (@named_pair name rs (named_distinct ok)) as (ss & sub & d & len & same).
  pose proof (restrict_valid ok sub d) as h.
  exists ss. split; [exact sub|]. split; [exact len|]. split; [exact h|].
  split; [exact (trace h)|]. split.
  - intros W u w. rewrite (exact_test h w), (exact_test ok w).
    unfold succeeds, peak, levels. destruct (ceiling u); [now rewrite same|reflexivity].
  - rewrite (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace h))),
      (numerical_exact (VEnvDeclsWF_to_VEnvWF (trace ok))).
    assert (eq : forall k, at_number (world ss) k <-> at_number (world rs) k).
    { intro k. rewrite (numbers h k), (numbers ok k). unfold peak, levels. now rewrite same. }
    split; intros p k; apply eq; apply p.
Qed.

Print Assumptions restrict_valid.
Print Assumptions named_distinct.
Print Assumptions pair_suffices.
