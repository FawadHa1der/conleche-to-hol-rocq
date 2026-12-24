(** At depth zero, a single pass over the axes reconstructs the
    entire zero test. An active coordinate always contributes at
    least its own value when more coordinates are turned on. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis RayLabels RaySmall RayMinimum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition axis i := repeat 0 i ++ [2].
Definition on (u:VLevel) i := 0 <? val (axis i) u.
Definition admitted U u := vlevel_wf U u /\ depth u <= 0.

Lemma read_axis i j : atn (axis i) j = if j =? i then 2 else 0.
Proof.
  unfold atn,axis. revert j. induction i;intros [|j];try reflexivity.
  - destruct j;reflexivity.
  - apply IHi.
Qed.

Lemma trigger U e : admitted U e -> forall xs, 0 < val xs e ->
  exists i, i < U /\ 0 < atn xs i /\ on e i = true.
Proof.
  unfold admitted,on. induction e as [|e ih|e ih v jh|e ih v jh|i];
    cbn [vlevel_wf depth];intros [wf cap] xs pos;cbn [vlevel_eval] in pos;try lia.
  - destruct wf as [a b]. apply Nat.max_lub_iff in cap as [c d].
    destruct (Nat.eq_dec (val xs e) 0).
    + destruct (jh (conj b d) xs ltac:(lia)) as (i & lt & nz & h).
      exists i. apply Nat.ltb_lt in h. split;[assumption|]. split;[assumption|].
      apply Nat.ltb_lt. cbn [vlevel_eval]. lia.
    + destruct (ih (conj a c) xs ltac:(lia)) as (i & lt & nz & h).
      exists i. apply Nat.ltb_lt in h. split;[assumption|]. split;[assumption|].
      apply Nat.ltb_lt. cbn [vlevel_eval]. lia.
  - destruct wf as [a b]. apply Nat.max_lub_iff in cap as [c d].
    unfold vlevel_imax_nat in pos.
    assert (nz : 0 < val xs v) by (destruct (val xs v);lia).
    destruct (jh (conj b d) xs nz) as (i & lt & p & h).
    exists i. apply Nat.ltb_lt in h. split;[assumption|]. split;[assumption|].
    apply Nat.ltb_lt. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val (axis i) v);lia.
  - exists i. split;[assumption|]. split;[assumption|].
    change ((0 <? atn (axis i) i) = true). rewrite read_axis,Nat.eqb_refl. reflexivity.
Qed.

Lemma dominates e i xs : depth e <= 0 -> on e i = true -> atn xs i <= val xs e.
Proof.
  unfold on. rewrite Nat.ltb_lt.
  induction e as [|e ih|e ih v jh|e ih v jh|j];cbn [depth vlevel_eval];intros cap pos;try lia.
  - unfold vlevel_imax_nat in *. destruct (val (axis i) v),(val xs v);lia.
  - fold (atn (axis i) j) in pos. rewrite read_axis in pos.
    destruct (Nat.eqb_spec j i) as [->|ne];[apply Nat.le_refl|lia].
Qed.

Lemma saturated U ys i e :
  admitted U e -> bits U ys -> 0 < atn ys i ->
  on e i = true -> val (set_at i 2 ys) e = 2.
Proof.
  intros [wf d] b pos active.
  pose proof (@dominates e i (set_at i 2 ys) d active) as bound.
  rewrite look,Nat.eqb_refl in bound by assumption.
  destruct (winner (set_at i 2 ys) wf) as [[lo _]|(j & t & k & nz & cap & eq & more)];[lia|].
  rewrite look in eq by assumption. pose proof (LevelAxis.bit j b).
  destruct (j =? i);lia.
Qed.

Lemma axis_clear U e xs : admitted U e ->
  (val xs e = 0 <-> forall i, i < U -> on e i = true -> atn xs i = 0).
Proof.
  intro ok. split.
  - intros z i k h. pose proof (@dominates e i xs (proj2 ok) h). lia.
  - intro none. destruct (Nat.eq_dec (val xs e) 0);[assumption|].
    destruct (@trigger U e ok xs ltac:(lia)) as (i & k & p & h). specialize (none i k h). lia.
Qed.

Print Assumptions read_axis.
Print Assumptions trigger.
Print Assumptions dominates.
Print Assumptions saturated.
Print Assumptions axis_clear.
