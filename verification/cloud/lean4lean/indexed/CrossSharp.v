(** Equal-size expressions denoting zero can have arbitrarily different
    costs. Even the worst-case upper bound from the level-node count
    is sharp when rejection is the final decision. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Universes UniverseSoundness Checker.
From Joint Require Import LimitGate CrossBase CrossLevel CrossInfer CrossCheck.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma cost_unique v n : level_has_meta v = false ->
  (forall m, level_equiv m v LZero = if n <=? m then Accept (zero v) else Decline OutOfFuel) ->
  cost v = n.
Proof.
  intros clean exact. destruct (cost_exact clean) as [_ [_ f]].
  assert (a := exact (cost v)). rewrite f, Nat.leb_refl in a.
  assert (b := f n). rewrite exact, Nat.leb_refl in b.
  apply Nat.le_antisymm; apply Nat.leb_le.
  - destruct (cost v <=? n); congruence.
  - destruct (n <=? cost v); congruence.
Qed.
Lemma wrap v : level_has_meta v = false -> cost (LMax LZero v) = S (cost v).
Proof.
  intro h. apply cost_unique; [exact h|].
  destruct (cost_exact h) as [p [_ test]].
  intros [|[|m]].
  - unfold level_equiv,normalize_level. cbn [level_has_meta orb]. now rewrite h.
  - destruct (cost v) eqn:z; [lia|].
    unfold level_equiv,normalize_level. cbn [level_has_meta orb]. now rewrite h.
  - change (level_equiv (S (S m)) (LMax LZero v) LZero =
      if cost v <=? S m then Accept (zero v) else Decline OutOfFuel).
    rewrite <- test. unfold level_equiv, normalize_level. cbn [level_has_meta orb]. rewrite h.
    change (normalize_aux (S (S m)) (LMax LZero v) [] 0)
      with (combine_levels (Accept []) (normalize_aux (S m) v [] 0)).
    destruct (normalize_aux (S m) v [] 0); reflexivity.
Qed.

Fixpoint slow n := match n with 0 => LZero | S k => LMax LZero (slow k) end.
Definition fast n := LIMax (slow n) LZero.
Lemma erase n : level_has_meta (slow n) = false /\ level_wf [] (slow n) = true /\
  (forall rho, level_eval rho (slow n) = 0) /\ cost (slow n) = S n.
Proof.
  induction n as [|n [a [b [c d]]]]; [repeat split; reflexivity|].
  cbn [slow]. rewrite (wrap a). repeat split; [exact a|exact b|exact c|now rewrite d].
Qed.
Lemma short n : cost (fast n) = 1.
Proof.
  destruct (erase n) as [a _]. apply cost_unique.
  - unfold fast. cbn. now rewrite a.
  - intros [|m]; unfold level_equiv,normalize_level,fast; cbn [level_has_meta]; rewrite a; reflexivity.
Qed.

Theorem equal_sizes n tail b m :
  level_nodes (fast n) = level_nodes (slow (S n)) /\
  (forall rho, level_eval rho (fast n) = level_eval rho (slow (S n))) /\
  compare tail [] m (fast n) b (negb b) =
    (if 7 <=? m then Accept tt else Decline OutOfFuel) /\
  compare tail [] m (slow (S n)) b (negb b) =
    (if 8+n <=? m then Accept tt else Decline OutOfFuel).
Proof.
  destruct (erase n) as [a [d [same c]]].
  split; [unfold fast; cbn [slow level_nodes]; lia|].
  split; [intro rho; symmetry; exact (same rho)|].
  assert (f:check_level [] (fast n) = Accept tt) by
    (unfold fast,check_level; cbn; now rewrite a,d).
  assert (s:check_level [] (slow (S n)) = Accept tt) by
    (unfold check_level; cbn; now rewrite a,d).
  rewrite (@check_exact _ _ f), (@check_exact _ _ s).
  unfold verdict,threshold,allowed,zero.
  rewrite short, (proj2 (proj2 (proj2 (erase (S n))))),
    (proj1 (proj2 (proj2 (erase (S n)))) ones).
  destruct b; split; reflexivity.
Qed.

Fixpoint climb n := match n with 0 => u | S k => LSucc (climb k) end.
Lemma climb_cost n :
  check_level [alpha] (climb n) = Accept tt /\ zero (climb n) = false /\
  level_nodes (climb n) = S n /\ cost (climb n) = S n.
Proof.
  assert (valid:check_level [alpha] (climb n) = Accept tt)
    by (induction n; [reflexivity|exact IHn]).
  assert (size:level_nodes (climb n) = S n) by
    (induction n; [reflexivity|exact (f_equal S (IHn valid))]).
  split; [exact valid|]. split; [destruct n; reflexivity|]. split; [exact size|].
  pose proof (no_meta valid) as h. destruct (cost_exact h) as [_ [upper test]].
  assert (empty:forall k, normalize_aux n (climb n) [] k = Decline OutOfFuel).
  { clear. induction n; intro k; [reflexivity|exact (IHn (S k))]. }
  specialize (test n). unfold level_equiv,normalize_level in test.
  rewrite h,empty in test. destruct (cost (climb n) <=? n) eqn:t; [discriminate|].
  apply Nat.leb_gt in t. lia.
Qed.

Theorem sharp n tail b m :
  let v := climb n in
  compare tail [alpha] m v b (negb b) =
    if 6 + level_nodes v <=? m then Reject TypeMismatch else Decline OutOfFuel.
Proof.
  cbv zeta. destruct (climb_cost n) as [valid [z [size c]]].
  rewrite (@check_exact _ _ valid). unfold verdict, threshold, allowed.
  rewrite z,size,c. destruct b; reflexivity.
Qed.

Print Assumptions cost_unique.
Print Assumptions wrap.
Print Assumptions erase.
Print Assumptions short.
Print Assumptions equal_sizes.
Print Assumptions climb_cost.
Print Assumptions sharp.
