(** Local tests for a global maximum, including both singular ends. *)
From Stdlib Require Import Arith Lia Bool.
From Joint Require Import MenuEnds MenuSlope MenuCount.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition best l r := forall h k, h+k=l+r -> deep h k<=deep l r.
Definition test l r :=
  0<l /\ 2<=r /\ (l=1 \/ rate (l-1)<=2^(S r)) /\ 2^r<=rate l.

Lemma interior h k : 0<h -> 2<=k -> deep h k=price h k.
Proof.
  intros pos many. unfold deep.
  destruct (Nat.eqb_spec h 0),(Nat.eqb_spec k 0),(Nat.eqb_spec k 1);auto;lia.
Qed.

Lemma step h k : 0<h -> 2<=k ->
  deep (S h) k+rate h=deep h (S k)+2^(S k).
Proof. intros. rewrite !interior by lia. apply move;lia. Qed.

Lemma small h : 2^2<rate h.
Proof. apply Nat.lt_le_trans with (rate 0);[cbn;lia|apply rising;lia]. Qed.

Lemma necessary l r : 3<=l+r -> best l r -> test l r.
Proof.
  intros size ok.
  assert (pos:0<l).
  { destruct l as [|l];[|lia]. destruct r as [|r];[lia|].
    specialize (ok 1 r ltac:(lia)). pose proof (@first r ltac:(lia)). lia. }
  assert (many:2<=r).
  { destruct r as [|[|r]];[| |lia];destruct l as [|l];try lia.
    - specialize (ok l 1 ltac:(lia)). pose proof (@last l ltac:(lia)). lia.
    - specialize (ok l 2 ltac:(lia)). pose proof (@side l ltac:(lia)). lia. }
  split;[assumption|]. split;[assumption|]. split.
  - destruct l as [|l];[lia|]. destruct (Nat.eq_dec l 0);[left;lia|right].
    replace (S l-1) with l by lia.
    specialize (ok l (S r) ltac:(lia)). pose proof (@step l r ltac:(lia) many). lia.
  - destruct r as [|r];[lia|]. destruct (le_dec 2 r) as [live|few].
    + specialize (ok (S l) r ltac:(lia)). pose proof (@step l r pos live). lia.
    + replace (S r) with 2 by lia. pose proof (small l). lia.
Qed.

Lemma sufficient l r : test l r -> best l r.
Proof.
  intros (pos & many & up & down) h k eq.
  destruct (le_dec h l) as [left|right].
  - revert h eq left. induction k as [|k ih];intros h eq le;[lia|].
    destruct (Nat.eq_dec h l) as [->|ne];[replace (S k) with r by lia;lia|].
    apply Nat.le_trans with (deep (S h) k);[|apply ih;lia].
    destruct (Nat.eq_dec h 0) as [->|live].
    + pose proof (@first k ltac:(lia)). lia.
    + destruct up as [one|up];[lia|].
      pose proof (@rising h (l-1) ltac:(lia)).
      assert (2^(S r)<=2^(S k)) by (apply Nat.pow_le_mono_r;lia).
      pose proof (@step h k ltac:(lia) ltac:(lia)). lia.
  - revert k eq right. induction h as [|h ih];intros k eq lt;[lia|].
    assert (under:deep h (S k)<=deep l r).
    { destruct (Nat.eq_dec h l) as [->|ne];[replace (S k) with r by lia;lia|apply ih;lia]. }
    destruct (le_dec 2 k) as [big|little].
    + pose proof (@rising l h ltac:(lia)).
      assert (2^(S k)<=2^r) by (apply Nat.pow_le_mono_r;lia).
      pose proof (@step h k ltac:(lia) big). lia.
    + destruct k as [|[|k]];[pose proof (@last h ltac:(lia))|pose proof (@side h ltac:(lia))|];lia.
Qed.

Theorem criterion l r : 3<=l+r -> (best l r <-> test l r).
Proof. split;[now apply necessary|apply sufficient]. Qed.

Print Assumptions interior.
Print Assumptions step.
Print Assumptions small.
Print Assumptions necessary.
Print Assumptions sufficient.
Print Assumptions criterion.
