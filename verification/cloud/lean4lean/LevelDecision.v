(** Constructive completeness of LeanPort's existing comparisons.
    No change to either algorithm. The first uncovered atom determines
    one valuation, computable even without a proof of non-equivalence. *)
From Stdlib Require Import List Bool Arith PeanoNat Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness.
From Joint Require Import AtomComplete GuardInvariant.
Import ListNotations.
Unset Implicit Arguments.

Definition sparse (M : nat) (rho : name -> nat) : Prop :=
  (forall x, rho x = 0 \/ rho x = 1 \/ rho x = M + 2) /\
  (forall x y, 1 < rho x -> 1 < rho y -> x = y).

Lemma probe_sparse a M : sparse M (probe a M).
Proof.
  split; [apply probe_range|]. intros x y.
  destruct a as [p k|p n k]; cbn [probe];
    destruct (name_mem x p), (name_mem y p); try lia.
  destruct (name_eqb n x) eqn:h, (name_eqb n y) eqn:g; try lia.
  apply name_eqb_eq in h. apply name_eqb_eq in g. congruence.
Qed.

Definition uncovered (xs ys : list sublevel) :=
  find (fun a => negb (existsb (sublevel_le a) ys)) xs.

Lemma covered xs ys : uncovered xs ys = None -> sublevels_le xs ys = true.
Proof.
  intro e. unfold sublevels_le. apply forallb_forall.
  intros a h. unfold uncovered in e.
  apply (find_none _ _ e a) in h. now apply negb_false_iff in h.
Qed.

Lemma uncovered_large fuel u v xs ys a M :
  normalize_level fuel u = Accept xs -> normalize_level fuel v = Accept ys ->
  uncovered xs ys = Some a -> succ_depth v <= M ->
  level_eval (probe a M) v < level_eval (probe a M) u.
Proof.
  intros hx hy ha lim. unfold uncovered in ha.
  apply find_some in ha as [member fails]. apply negb_true_iff in fails.
  destruct (normalize_level_depth _ _ _ hx) as [good _].
  destruct (normalize_level_depth _ _ _ hy) as [ok bound].
  rewrite Forall_forall in good.
  rewrite <- (normalize_level_sound fuel _ _ _ hx), <- (normalize_level_sound fuel _ _ _ hy).
  eapply Nat.lt_le_trans; [|exact (sublevel_member_bound _ a xs member)].
  apply atom_separates; [auto|exact ok|lia|exact fails].
Qed.

Definition counterexample fuel u v :=
  match normalize_level fuel u, normalize_level fuel v with
  | Accept xs, Accept ys =>
      match uncovered xs ys with
      | Some a => Some a
      | None => uncovered ys xs
      end
  | _, _ => None
  end.

Theorem negative_witness fuel u v M :
  level_equiv fuel u v = Accept false ->
  Nat.max (succ_depth u) (succ_depth v) <= M ->
  exists a, counterexample fuel u v = Some a /\
    level_eval (probe a M) u <> level_eval (probe a M) v.
Proof.
  unfold level_equiv, counterexample.
  destruct (normalize_level fuel u) as [xs| |] eqn:hx; simpl; try discriminate.
  destruct (normalize_level fuel v) as [ys| |] eqn:hy; simpl; try discriminate.
  intros test bound.
  destruct (uncovered xs ys) as [a|] eqn:ha.
  - exists a. split; [reflexivity|].
    pose proof (uncovered_large fuel u v xs ys a M hx hy ha ltac:(lia)). lia.
  - destruct (uncovered ys xs) as [a|] eqn:hb.
    + exists a. split; [reflexivity|].
      pose proof (uncovered_large fuel v u ys xs a M hy hx hb ltac:(lia)). lia.
    + rewrite (covered _ _ ha), (covered _ _ hb) in test. discriminate.
Qed.

Theorem small_model fuel u v M :
  level_has_meta u = false -> level_has_meta v = false ->
  Nat.max (level_nodes u) (level_nodes v) <= fuel ->
  Nat.max (succ_depth u) (succ_depth v) <= M ->
  (level_equiv fuel u v = Accept true <->
   forall rho, sparse M rho -> level_eval rho u = level_eval rho v).
Proof.
  intros hu hv enough depth. split.
  - intros h rho _. exact (level_equiv_sound _ _ _ _ h).
  - intros all.
    destruct (level_comparisons_sufficient_fuel fuel u v hu hv enough) as [_ [[|] test]].
    + exact test.
    + destruct (negative_witness _ _ _ _ test depth) as [a [_ h]].
      contradiction (h (all _ (probe_sparse a M))).
Qed.

Theorem exact_equality fuel u v :
  level_has_meta u = false -> level_has_meta v = false ->
  Nat.max (level_nodes u) (level_nodes v) <= fuel ->
  (level_equiv fuel u v = Accept true <->
   forall rho, level_eval rho u = level_eval rho v).
Proof.
  intros hu hv enough. split.
  - intros h rho. exact (level_equiv_sound _ _ _ _ h).
  - intro h. apply (proj2 (small_model fuel u v _ hu hv enough (Nat.le_refl _))). auto.
Qed.

Theorem exact_order fuel u v :
  level_has_meta u = false -> level_has_meta v = false ->
  Nat.max (level_nodes u) (level_nodes v) <= fuel ->
  (level_le fuel u v = Accept true <->
   forall rho, sparse (succ_depth v) rho -> level_eval rho u <= level_eval rho v).
Proof.
  intros hu hv enough. split.
  - intros h rho _. exact (level_le_sound _ _ _ _ h).
  - intro all. unfold level_le.
    destruct (normalize_level_sufficient_fuel fuel u hu ltac:(lia)) as [xs hx].
    destruct (normalize_level_sufficient_fuel fuel v hv ltac:(lia)) as [ys hy].
    rewrite hx, hy. simpl. f_equal.
    destruct (uncovered xs ys) as [a|] eqn:ha.
    + pose proof (uncovered_large _ _ _ _ _ _ _ hx hy ha (Nat.le_refl _)).
      specialize (all _ (probe_sparse a (succ_depth v))). lia.
    + exact (covered _ _ ha).
Qed.

Print Assumptions probe_sparse.
Print Assumptions negative_witness.
Print Assumptions small_model.
Print Assumptions exact_equality.
Print Assumptions exact_order.
