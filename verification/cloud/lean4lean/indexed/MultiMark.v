(** Secondary markers for the finite and eventual models of an entire
    recursor list. The primary code supplies the typed recursor. The
    secondary atom is observable as a sort value, never in D, so it
    records the original valuation even for equal eventual offsets. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StrengthClosed Spectrum SortPath
  Marked MarkedEval MarkedSound ConstantGraph Eventual FibreLevel
  FibreSound FibreBound JoinLevel MultiDecl MultiGraph MultiSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition horizon m js u :=
  M 2 m (rank (classify u)) (vlevel_eval js u).

Lemma horizon_ext m js u v :
  vlevel_equiv u v -> horizon m js u = horizon m js v.
Proof.
  intro h. unfold horizon. now rewrite (classify_eq h), (h js).
Qed.

Lemma horizon_sem m js : Graph.Hierarchy (horizon m js).
Proof.
  constructor.
  - intro u. unfold horizon. cbn [classify vlevel_eval].
    destruct (classify u) as [c|k].
    + split; [intros [|t|F t] h|intros [|t|F t] s h]; cbn in h; try contradiction; lia.
    + exact (m_sort 2 m (k+3) _).
  - intros u v h. rewrite (horizon_ext m js h). apply eqv_refl.
  - intros u v A B. exact (@Eventual.formation (classify u) (classify v) A B).
  - intros A x y a b c. exact (@u_thin 2 0 A x y ltac:(lia) a b c).
Qed.

Lemma horizon_tracks m js v : vlevel_wf 1 v -> tracks (horizon m js) v.
Proof. intro w. exact (eventual_tracks w). Qed.

Lemma ceiling_classify u :
  ceiling u = match classify u with fixed k => Some k | growing _ => None end.
Proof.
  induction u as [|u ih|u ih v jh|u ih v jh|i]; cbn [classify ceiling]; try reflexivity.
  - rewrite ih. destruct (classify u); reflexivity.
  - rewrite ih,jh. destruct (classify u), (classify v); reflexivity.
  - rewrite ih,jh. destruct (classify u), (classify v) as [[|n]|n]; reflexivity.
Qed.

Definition finite_level u := exists k, ceiling u = Some k.
Definition limit_link u v :=
  vlevel_equiv u v \/ (finite_level u /\ finite_level v).

Lemma high_horizon u v :
  (forall m js, eqv (horizon m js u) (horizon m js v)) ->
  2 <= rank (classify u) -> vlevel_equiv u v.
Proof.
  intros e hi js. specialize (e (vlevel_eval js u) js).
  assert (hv : 2 <= rank (classify v)).
  { apply (proj1 (mark_test 2 (vlevel_eval js u) _ (vlevel_eval js v))).
    apply e. apply mark_test. exact hi. }
  symmetry. apply (proj1 (@mark_read 2 _ _ _ hv)).
  apply e. apply (proj2 (@mark_read 2 _ _ _ hi)). reflexivity.
Qed.

Theorem horizon_exact u v :
  (forall m js, eqv (horizon m js u) (horizon m js v)) <-> limit_link u v.
Proof.
  unfold limit_link, finite_level. rewrite !ceiling_classify. split.
  - intro e. destruct (classify u) as [i|i] eqn:a, (classify v) as [j|j] eqn:b.
    + right. split; eexists; reflexivity.
    + left. apply vlevel_equiv_symm. apply high_horizon.
      * intros m js. exact (eqv_sym (e m js)).
      * rewrite b. cbn. lia.
    + left. apply (high_horizon e). rewrite a. cbn. lia.
    + left. apply (high_horizon e). rewrite a. cbn. lia.
  - intros [h|[[a h] [b g]]] m js.
    + rewrite (horizon_ext m js h). apply eqv_refl.
    + unfold horizon. destruct (classify u), (classify v); try discriminate.
      exact (eqv_trans (@mark_low 2 0 _ _ (le_n 2))
        (eqv_sym (@mark_low 2 0 _ _ (le_n 2)))).
Qed.

Lemma finite_ext b m ls js u v : vlevel_equiv u v ->
  marked_sorts b m ls js u = marked_sorts b m ls js v.
Proof. intro h. unfold marked_sorts. now rewrite (h ls), (h js). Qed.

Lemma finite_tracks b m ls js v : vlevel_eval [b] v <= b ->
  tracks (marked_sorts b m ls js) v.
Proof.
  intros cap u. destruct (Nat.lt_ge_cases b (vlevel_eval ls u)) as [gt|le].
  - left. exact (observes_cut gt).
  - right. apply marked_thin. rewrite vlevel_inst_eval. cbn [map].
    exact (Nat.le_trans _ _ _ (unary_mono v le) cap).
Qed.

Section Mark.
Context {rs:list entry} (ok:valid rs).

Lemma path_value sorts : Graph.Hierarchy sorts ->
  (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  (forall v, In v (levels rs) -> tracks sorts v) ->
  forall W G A B, cast_path (world rs) W G A B ->
  eqv (ConstantGraph.denote sorts (@image sorts rs) (fun _ _ => False) A)
      (ConstantGraph.denote sorts (@image sorts rs) (fun _ _ => False) B).
Proof.
  intros sem ext tr W G A B path.
  induction path as [A B l h|A B C _ ih _ jh].
  - exact (ConstantGraph.closed_eq sem (@signatures sorts rs ok ext)
      (@rules sorts rs ok tr) (ex_intro _ _ h)).
  - exact (eqv_trans ih jh).
Qed.

Theorem finite_detection b : vlevel_eval [b] (peak rs) <= b ->
  detects (world rs) b.
Proof.
  intros bound W G u v wg path.
  apply (proj1 (marked_exact b u v)). intros m ls js.
  refine (path_value (marked_hierarchy b m ls js) (finite_ext b m ls js) _ path).
  intros w member. apply finite_tracks.
  exact (Nat.le_trans _ _ _ (member_le b member) bound).
Qed.

Theorem limit_detection W G u v :
  cast_path (world rs) W G (VSort u) (VSort v) -> limit_link u v.
Proof.
  intro path. apply (proj1 (horizon_exact u v)). intros m js.
  refine (path_value (horizon_sem m js) (horizon_ext m js) _ path).
  intros w member. exact (horizon_tracks m js (proj1 (Forall_forall _ _) (proj2 ok) w member)).
Qed.
End Mark.

Print Assumptions horizon_ext.
Print Assumptions horizon_sem.
Print Assumptions horizon_tracks.
Print Assumptions ceiling_classify.
Print Assumptions high_horizon.
Print Assumptions horizon_exact.
Print Assumptions finite_ext.
Print Assumptions finite_tracks.
Print Assumptions path_value.
Print Assumptions finite_detection.
Print Assumptions limit_detection.
