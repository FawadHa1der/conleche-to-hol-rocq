(** A single universe parameter is shared between the index and the
    motive. Track both the semantic universe of an instance and the
    numerical ranks obtained by iterating the motive from zero. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SparseUniverse Eventual Unbounded.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma fixed_instance v u c :
  vlevel_wf 1 v -> classify u = fixed c ->
  classify (vlevel_inst [u] v) = fixed (vlevel_eval [c] v).
Proof.
  intros w h. induction v as [|v ih|v ih x jh|v ih x jh|i];
    cbn [vlevel_wf] in w; cbn [vlevel_inst classify vlevel_eval].
  - reflexivity.
  - now rewrite (ih w).
  - now rewrite (ih (proj1 w)), (jh (proj2 w)).
  - rewrite (ih (proj1 w)), (jh (proj2 w)). destruct (vlevel_eval [c] x); reflexivity.
  - assert (i = 0) by lia. subst i. exact h.
Qed.

Theorem shared_level v u :
  vlevel_wf 1 v ->
  ((L u = U 2 0 /\ L (vlevel_inst [u] v) = U 2 0) \/ exists k, L u = U 2 (k+3)).
Proof.
  intro w. unfold L. destruct (classify u) as [c|k] eqn:h.
  - rewrite (fixed_instance w h). left. now split.
  - right. now exists k.
Qed.

Lemma first_entry v : vlevel_wf 1 v -> forall ls,
  vlevel_eval ls v = vlevel_eval [hd 0 ls] v.
Proof.
  induction v as [|v ih|v ih x jh|v ih x jh|i];
    cbn [vlevel_wf]; intros w ls; cbn [vlevel_eval].
  - reflexivity.
  - now rewrite (ih w ls).
  - now rewrite (ih (proj1 w) ls), (jh (proj2 w) ls).
  - now rewrite (ih (proj1 w) ls), (jh (proj2 w) ls).
  - assert (i = 0) by lia. subst i. destruct ls; reflexivity.
Qed.

Lemma eventual_one v : vlevel_wf 1 v ->
  exists N, forall n, N <= n -> vlevel_eval [n] v = value (classify v) n.
Proof.
  intro w. destruct (eventually v) as [N h]. exists N.
  intros n hn. specialize (h (S N) n (Nat.le_succ_diag_r N) hn).
  rewrite (first_entry w) in h. exact h.
Qed.

(** The additive offset is exactly the one computed by [classify].
    For positive inputs the value at one supplies the constant term. *)
Theorem positive_formula v : vlevel_wf 1 v ->
  forall n, 0 < n ->
    vlevel_eval [n] v =
    match classify v with
    | fixed c => c
    | growing k => Nat.max (vlevel_eval [1] v) (n+k)
    end.
Proof.
  intros w n hn. destruct (eventual_one w) as [N h].
  destruct (diagonal_shape w) as [[_ [c e]] | [c [j e]]];
    unfold diagonal in e; cbn [repeat] in e.
  - specialize (h (S (N+c)) ltac:(lia)).
    rewrite e in h by lia. rewrite (e n hn), (e 1 (le_n 1)).
    destruct (classify v); cbn [value] in *; lia.
  - destruct (classify v) as [b|k] eqn:s.
    + specialize (h (S (N+b)) ltac:(lia)).
      rewrite e in h by lia. cbn [value] in h. lia.
    + specialize (h (S (N+c)) ltac:(lia)).
      rewrite e in h by lia. cbn [value] in h.
      rewrite (e n hn), (e 1 (le_n 1)). lia.
Qed.

Definition advances v :=
  0 < vlevel_eval [0] v /\ exists k, classify v = growing (S k).

Fixpoint orbit v n :=
  match n with 0 => 0 | S m => vlevel_eval [orbit v m] v end.

Lemma advances_dec v : {advances v} + {~ advances v}.
Proof.
  unfold advances. destruct (vlevel_eval [0] v) as [|c].
  - right. intros [bad _]. lia.
  - destruct (classify v) as [d|[|k]].
    + right. intros [_ [k h]]. discriminate.
    + right. intros [_ [k h]]. discriminate.
    + left. split; [lia|now exists k].
Defined.

Theorem advances_iff v : vlevel_wf 1 v ->
  (advances v <-> vlevel_le (VLSucc (VLParam 0)) v).
Proof.
  intro w. split.
  - intros [pos [k h]] ls. rewrite (first_entry w ls).
    change (S (nth 0 ls 0) <= vlevel_eval [hd 0 ls] v).
    replace (nth 0 ls 0) with (hd 0 ls) by (destruct ls; reflexivity).
    destruct (hd 0 ls) as [|m]; [exact pos|].
    rewrite (positive_formula w (Nat.lt_0_succ m)), h. lia.
  - intro h. split; [exact (h [0])|].
    destruct (eventual_one w) as [N e].
    assert (rise : forall n, N <= n -> S n <= value (classify v) n).
    { intros n le. rewrite <- e by exact le. exact (h [n]). }
    destruct (classify v) as [c|[|k]].
    + specialize (rise (N+c) ltac:(lia)). cbn [value] in rise. lia.
    + specialize (rise N (le_n N)). cbn [value] in rise. lia.
    + now exists k.
Qed.

Theorem orbit_dominates v : vlevel_wf 1 v -> advances v ->
  forall n, n <= orbit v n.
Proof.
  intros w h n. induction n as [|n ih]; [exact (le_n 0)|].
  exact (Nat.le_trans _ _ _ (proj1 (Nat.succ_le_mono _ _) ih)
    (proj1 (advances_iff w) h [orbit v n])).
Qed.

Lemma unary_mono v x y : x <= y -> vlevel_eval [x] v <= vlevel_eval [y] v.
Proof.
  intro le. induction v as [|v ih|a ia b ib|a ia b ib|[|[|i]]];
    cbn [vlevel_eval nth]; try lia.
  unfold vlevel_imax_nat. destruct (vlevel_eval [x] b), (vlevel_eval [y] b); lia.
Qed.

Lemma orbit_bound v b : vlevel_eval [b] v <= b -> forall n, orbit v n <= b.
Proof.
  intro cap. induction n as [|n ih]; [apply Nat.le_0_l|].
  exact (Nat.le_trans _ _ _ (unary_mono v ih) cap).
Qed.

(** A zero start is absorbing. At a positive start a constant level
    reaches its eventual value, and a level with offset zero reaches
    the larger of the start and its positive-input floor. *)
Theorem orbit_fixed v : vlevel_wf 1 v -> ~ advances v ->
  vlevel_eval [orbit v 2] v = orbit v 2.
Proof.
  intros w stop. cbn [orbit].
  destruct (vlevel_eval [0] v) as [|a] eqn:start; [now rewrite start|].
  pose proof (unary_mono v (Nat.le_0_l (S a))) as le.
  assert (positive : 0 < vlevel_eval [S a] v) by lia.
  rewrite (positive_formula w positive).
  pose proof (positive_formula w (Nat.lt_0_succ a)) as second.
  destruct (classify v) as [c|[|k]] eqn:h; try lia.
  exfalso. apply stop. split; [lia|now exists k].
Qed.

Theorem orbit_unbounded v : vlevel_wf 1 v ->
  ((forall b, exists n, b <= orbit v n) <-> advances v).
Proof.
  intro w. split.
  - intro un. destruct (advances_dec v) as [h|h]; [exact h|].
    destruct (un (S (orbit v 2))) as [n big].
    pose proof (orbit_bound (Nat.eq_le_incl _ _ (orbit_fixed w h)) n). lia.
  - intros h b. exists b. exact (orbit_dominates w h b).
Qed.

Theorem orbit_exact v k : vlevel_wf 1 v ->
  ((exists n, k <= orbit v n) <-> forall b, vlevel_eval [b] v <= b -> k <= b).
Proof.
  intro w. split.
  - intros [n le] b cap. exact (Nat.le_trans _ _ _ le (orbit_bound cap n)).
  - intro least. destruct (advances_dec v) as [h|h].
    + exists k. exact (orbit_dominates w h k).
    + exists 2. exact (least _ (Nat.eq_le_incl _ _ (orbit_fixed w h))).
Qed.

(** The same formula gives the complete tail in both cases. In the
    advancing case the offset is added on every step after the second. *)
Theorem orbit_tail v n : vlevel_wf 1 v ->
  orbit v (S (S n)) = orbit v 2 +
    match vlevel_eval [0] v, classify v with
    | S _, growing k => n*k
    | _, _ => 0
    end.
Proof.
  intro w. destruct (advances_dec v) as [[pos [k h]]|stop].
  - rewrite h. destruct (vlevel_eval [0] v) as [|a] eqn:entry; [lia|].
    pose proof (positive_formula w (Nat.lt_0_succ a)) as next.
    rewrite h in next.
    assert (base : orbit v 2 = Nat.max (vlevel_eval [1] v) (S a + S k)).
    { cbn [orbit]. rewrite entry. exact next. }
    induction n as [|n ih]; [cbn [Nat.mul]; lia|].
    change (vlevel_eval [orbit v (S (S n))] v = orbit v 2 + S n * S k).
    rewrite (positive_formula w (n:=orbit v (S (S n))) ltac:(lia)), h, Nat.mul_succ_l.
    lia.
  - assert (stable : orbit v (S (S n)) = orbit v 2).
    { induction n as [|n ih]; [reflexivity|].
      change (vlevel_eval [orbit v (S (S n))] v = orbit v 2).
      rewrite ih. exact (orbit_fixed w stop). }
    destruct (vlevel_eval [0] v) as [|a] eqn:entry; [lia|].
    destruct (classify v) as [c|[|k]] eqn:h; try lia.
    exfalso. apply stop. split; [lia|now exists k].
Qed.

Definition reaches v k :=
  if advances_dec v then true else Nat.leb k (orbit v 2).

Theorem reaches_iff v k : vlevel_wf 1 v ->
  (reaches v k = true <-> exists n, k <= orbit v n).
Proof.
  intro w. unfold reaches. destruct (advances_dec v) as [h|stop].
  - split; [intro; exists k; exact (orbit_dominates w h k)|reflexivity].
  - rewrite Nat.leb_le. split; [intro le; now exists 2|].
    intro r. exact (proj1 (orbit_exact k w) r _ (Nat.eq_le_incl _ _ (orbit_fixed w stop))).
Qed.

(** The two-step cutoff in the bounded case is sharp. *)
Definition plateau :=
  VLMax (VLSucc VLZero)
    (VLIMax (VLSucc (VLSucc (VLSucc (VLSucc VLZero)))) (VLParam 0)).

Lemma two_steps_needed :
  vlevel_wf 1 plateau /\ ~ advances plateau /\
  orbit plateau 1 = 1 /\ orbit plateau 2 = 4 /\ orbit plateau 3 = 4.
Proof.
  split; [cbn; auto|]. split; [intros [_ [k h]]; discriminate|].
  repeat split; reflexivity.
Qed.

Print Assumptions fixed_instance.
Print Assumptions shared_level.
Print Assumptions first_entry.
Print Assumptions eventual_one.
Print Assumptions positive_formula.
Print Assumptions advances_dec.
Print Assumptions advances_iff.
Print Assumptions orbit_dominates.
Print Assumptions unary_mono.
Print Assumptions orbit_bound.
Print Assumptions orbit_fixed.
Print Assumptions orbit_unbounded.
Print Assumptions orbit_exact.
Print Assumptions orbit_tail.
Print Assumptions reaches_iff.
Print Assumptions two_steps_needed.
