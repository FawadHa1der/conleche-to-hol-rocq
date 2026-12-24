(** Exact sort judgments for arbitrary finite indexed recursor lists.
    The uniform criterion is the union, over all passing selector tests,
    of the corresponding link relations. Equivalently there is a
    finite cutoff, or all constant levels are mutually connected while
    unbounded symbolic levels require genuine universe equivalence. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratClosed StrengthClosed Spectrum SortPath
  Eventual FibreLevel MultiDecl MultiSpectrum MultiMark MultiPair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition related rs u v :=
  if advances_dec (peak rs) then limit_link u v
  else link (orbit (peak rs) 2) u v.

Lemma limit_bound u v : limit_link u v -> exists n, link n u v.
Proof.
  intros [eq|[[i a] [j b]]]; [exists 0; now left|].
  pose proof (ceiling_spec u) as p. pose proof (ceiling_spec v) as q.
  rewrite a in p. rewrite b in q. exists (S (S (i+j))).
  right. split; intro ls; [rewrite p|rewrite q]; lia.
Qed.

Section Sorts.
Context {rs:list entry} (ok:valid rs).
Let E := world rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma above_all : advances (peak rs) -> forall n, at_number E n.
Proof.
  intros adv n. apply (proj2 (least_closed ok n)). exists n.
  exact (orbit_dominates (peak_wf ok) adv n).
Qed.

Lemma witnesses u v : related rs u v -> exists n, at_number E n /\ link n u v.
Proof.
  unfold related. destruct (advances_dec (peak rs)) as [adv|stop].
  - intro h. destruct (limit_bound h) as [n l]. exists n. exact (conj (above_all adv n) l).
  - intro h. exists (orbit (peak rs) 2). exact (conj (orbit_reached ok 2) h).
Qed.

Lemma bounded_detection : ~ advances (peak rs) -> detects E (orbit (peak rs) 2).
Proof.
  intro stop. apply (finite_detection ok).
  exact (Nat.eq_le_incl _ _ (orbit_fixed (peak_wf ok) stop)).
Qed.

Context {W:nat} {G:list VExpr} (wg:VCtxWF E W G).

Lemma path_bound u v : cast_path E W G (VSort u) (VSort v) -> related rs u v.
Proof.
  intro p. unfold related. destruct (advances_dec (peak rs)) as [adv|stop].
  - exact (limit_detection ok p).
  - exact (bounded_detection stop wg p).
Qed.

Theorem sort_paths u v : vlevel_wf W u -> vlevel_wf W v ->
  (cast_path E W G (VSort u) (VSort v) <-> related rs u v).
Proof.
  intros wu wv. split; [apply path_bound|].
  intro h. destruct (witnesses h) as [n [s l]].
  exact (link_path wf s wg wu wv l).
Qed.

Theorem sort_types u v : vlevel_wf W u -> vlevel_wf W v ->
  (VHasType E W G (VSort u) (VSort v) <-> related rs (VLSucc u) v).
Proof.
  intros wu wv. rewrite <- (@sort_paths (VLSucc u) v wu wv).
  split; [apply (sort_path wf wg)|]. intro p. exact (cast_apply p (VHasType_sort E W G u wu)).
Qed.

Lemma common_sort_bound u v T : VHasType E W G (VSort u) T ->
  VHasType E W G (VSort v) T -> related rs (VLSucc u) (VLSucc v).
Proof.
  intros x y. exact (path_bound (cast_join (sort_path wf wg x) (cast_reverse (sort_path wf wg y)))).
Qed.

Theorem sort_equalities u v : vlevel_wf W u -> vlevel_wf W v ->
  (VIsDefEqU E W G (VSort u) (VSort v) <-> related rs (VLSucc u) (VLSucc v)).
Proof.
  intros wu wv. split.
  - intros [T e]. exact (common_sort_bound (VIsDefEq_refl_l e) (VIsDefEq_refl_r e)).
  - intro h. destruct (witnesses h) as [n [s l]]. eexists. exact (link_eq wf s wg wu wv l).
Qed.

Theorem sort_joint u v T :
  VIsDefEq E W G (VSort u) (VSort v) T <->
    VHasType E W G (VSort u) T /\ VHasType E W G (VSort v) T.
Proof.
  split; [intro h; exact (conj (VIsDefEq_refl_l h) (VIsDefEq_refl_r h))|].
  intros [x y]. destruct (witnesses (common_sort_bound x y)) as [n [s l]].
  exact (cast_apply (sort_path wf wg x)
    (link_eq wf s wg (VIsDefEq_sort_inv_l x) (VIsDefEq_sort_inv_l y) l)).
Qed.

Theorem sort_injective :
  SortedSortInjectivity E <-> ~ at_number E 4.
Proof.
  split; [intros inj s; exact (fourth_not_injective wf s inj)|].
  intro no. destruct (advances_dec (peak rs)) as [adv|stop].
  - exact (False_rect _ (no (above_all adv 4))).
  - apply (injective_below_four wf (bounded_detection stop)).
    assert (lt : ~ 4 <= orbit (peak rs) 2)
      by (intro le; exact (no (proj2 (finite_cut ok stop 4) le))). lia.
Qed.
End Sorts.

Print Assumptions limit_bound.
Print Assumptions above_all.
Print Assumptions witnesses.
Print Assumptions bounded_detection.
Print Assumptions path_bound.
Print Assumptions sort_paths.
Print Assumptions sort_types.
Print Assumptions common_sort_bound.
Print Assumptions sort_equalities.
Print Assumptions sort_joint.
Print Assumptions sort_injective.

Lemma shallow_finite n u : shallow n u -> finite_level u.
Proof.
  intro low. pose proof (ceiling_spec u) as h. unfold finite_level.
  destruct (ceiling u) as [k|]; [now exists k|].
  destruct (h n) as [ls high]. specialize (low ls). lia.
Qed.

Theorem link_union rs u v : valid rs ->
  (related rs u v <-> exists n, at_number (world rs) n /\ link n u v).
Proof.
  intro ok. split; [apply (witnesses ok)|].
  intros [n [s [eq|[a b]]]]; unfold related; destruct (advances_dec (peak rs)) as [adv|stop].
  - now left.
  - now left.
  - right. exact (conj (shallow_finite a) (shallow_finite b)).
  - pose proof (proj1 (finite_cut ok stop n) s) as le.
    right. split; intro ls; [exact (Nat.le_trans _ _ _ (a ls) le)|exact (Nat.le_trans _ _ _ (b ls) le)].
Qed.

Lemma same_relation rs ss : valid rs -> valid ss ->
  (forall n, at_number (world rs) n <-> at_number (world ss) n) ->
  forall u v, related rs u v <-> related ss u v.
Proof.
  intros r s eq u v. rewrite (link_union u v r), (link_union u v s).
  split; intros [n [a b]]; exists n; split; [apply eq| |apply eq|]; assumption.
Qed.

(** The comparison can use different valid contexts in the two
    environments. This only compares queries about sorts. *)
Definition same_sorts rs ss := forall W G H u v,
  VCtxWF (world rs) W G -> VCtxWF (world ss) W H ->
  vlevel_wf W u -> vlevel_wf W v ->
  (cast_path (world rs) W G (VSort u) (VSort v) <->
   cast_path (world ss) W H (VSort u) (VSort v)) /\
  (VHasType (world rs) W G (VSort u) (VSort v) <->
   VHasType (world ss) W H (VSort u) (VSort v)) /\
  (VIsDefEqU (world rs) W G (VSort u) (VSort v) <->
   VIsDefEqU (world ss) W H (VSort u) (VSort v)).

Theorem two_recursors rs : valid rs -> exists ss,
  incl ss rs /\ length ss <= 2 /\ valid ss /\ same_sorts rs ss /\
  (SortedSortInjectivity (world rs) <-> SortedSortInjectivity (world ss)).
Proof.
  intro r. destruct (pair_suffices r) as (ss & inc & len & s & _ & eq & _).
  assert (nums : forall n, at_number (world rs) n <-> at_number (world ss) n).
  { intro n. symmetry. exact (eq 0 _ (strat_numeral_wf n)). }
  exists ss. split; [exact inc|]. split; [exact len|]. split; [exact s|]. split.
  - intros W G H u v g h a b. rewrite (sort_paths r g a b), (sort_paths s h a b),
      (sort_types r g a b), (sort_types s h a b),
      (sort_equalities r g a b), (sort_equalities s h a b).
    split; [apply (same_relation r s nums)|split; apply (same_relation r s nums)].
  - rewrite (sort_injective r), (sort_injective s), (nums 4). reflexivity.
Qed.

(** Even in the numerical limit the unmarked eventual model would
    miss this distinction at u = 0. *)
Definition first := VLSucc (VLParam 0).
Definition bumped := VLMax first (strat_numeral 2).

Theorem symbolic_gap rs : valid rs ->
  Eventual.L first = Eventual.L bumped /\
  ~ cast_path (world rs) 1 [] (VSort first) (VSort bumped) /\
  ~ VHasType (world rs) 1 [] (VSort (VLParam 0)) (VSort bumped).
Proof.
  intro ok. assert (no : ~ cast_path (world rs) 1 [] (VSort first) (VSort bumped)).
  { intro p. destruct (limit_detection ok p) as [e|[[k h] _]].
    - discriminate (e []).
    - discriminate h. }
  split; [reflexivity|]. split; [exact no|].
  intro t. exact (no (@sort_path (world rs) 1 [] _ _ (VEnvDeclsWF_to_VEnvWF (trace ok)) I t)).
Qed.

Print Assumptions shallow_finite.
Print Assumptions link_union.
Print Assumptions same_relation.
Print Assumptions two_recursors.
Print Assumptions symbolic_gap.

(** Sort typing recovers every selector rank from three on. Lower
    ranks cannot affect any of the three kinds of sort query. *)
Theorem numerical_probe rs k : valid rs ->
  (VHasType (world rs) 0 [] (VSort (strat_numeral k)) (VSort VLZero) <->
    at_number (world rs) (S (S (S k)))).
Proof.
  intro ok. rewrite (@sort_types rs ok 0 [] I _ VLZero (strat_numeral_wf k) I),
    (link_union _ _ ok). split.
  - intros [n [s [bad|[a _]]]].
    + discriminate (bad []).
    + refine (downward (VEnvDeclsWF_to_VEnvWF (trace ok)) _ s).
      specialize (a []). cbn [vlevel_eval] in a. now rewrite strat_numeral_eval in a.
  - intro s. exists (S (S (S k))). split; [exact s|].
    right. split; intro ls; cbn [vlevel_eval]; [now rewrite strat_numeral_eval|lia].
Qed.

Lemma high_relation rs ss : valid rs -> valid ss ->
  (forall k, at_number (world rs) (S (S (S k))) -> at_number (world ss) (S (S (S k)))) ->
  forall u v, related rs u v -> related ss u v.
Proof.
  intros r s high u v. rewrite (link_union _ _ r), (link_union _ _ s).
  intros [n [a b]]. destruct (le_lt_dec 3 n) as [le|small].
  - exists n. split; [|exact b].
    replace n with (S (S (S (n-3)))) in * by lia. now apply high.
  - exists 0. split; [exact (at_zero (VEnvDeclsWF_to_VEnvWF (trace s)))|].
    left. destruct b as [eq|[x y]]; [exact eq|]. intro ls. specialize (x ls). specialize (y ls). lia.
Qed.

Theorem same_sorts_exact rs ss : valid rs -> valid ss ->
  (same_sorts rs ss <->
    forall k, at_number (world rs) (S (S (S k))) <-> at_number (world ss) (S (S (S k)))).
Proof.
  intros r s. split.
  - intros h k. rewrite <- (numerical_probe k r), <- (numerical_probe k s).
    exact (proj1 (proj2 (h 0 [] [] (strat_numeral k) VLZero I I (strat_numeral_wf k) I))).
  - intros nums W G H u v g h a b.
    assert (same : forall x y, related rs x y <-> related ss x y).
    { intros x y. split; [apply (high_relation r s (fun k => proj1 (nums k)))|
        apply (high_relation s r (fun k => proj2 (nums k)))]. }
    rewrite (sort_paths r g a b), (sort_paths s h a b),
      (sort_types r g a b), (sort_types s h a b),
      (sort_equalities r g a b), (sort_equalities s h a b).
    split; [apply same|split; apply same].
Qed.

Print Assumptions numerical_probe.
Print Assumptions high_relation.
Print Assumptions same_sorts_exact.
