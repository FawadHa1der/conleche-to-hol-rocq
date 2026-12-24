(** Dominance of arity four for every budget from 20 onward.
    At least six calls are improved by introducing a doubler.
    Arity five needs its own strict comparison one period earlier. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From Joint Require Import ComposeOpt.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition strict n :=
  forall k d,S k+d=n -> d<>4 -> d*S (peak k)<peak n.

Lemma split_large k d : 6<=d -> d*S (peak k)<peak (S k+d).
Proof.
  intro large.
  pose proof (@upper (k+3) k 2 ltac:(lia)) as double.
  pose proof (@upper (S k+d) (k+3) (d-3) ltac:(lia)) as outer.
  eapply Nat.lt_le_trans;[|exact outer].
  replace d with (6+(d-6)) by lia.
  nia.
Qed.

Lemma force n : 0<n -> strict n -> peak n=4*S (peak (n-5)).
Proof.
  destruct n as [|n];intros pos ok;[lia|].
  destruct (witness n) as (k & d & weight & hit).
  destruct (Nat.eq_dec d 4) as [->|other].
  - replace (S n-5) with k by lia. exact hit.
  - specialize (ok k d ltac:(lia) other). lia.
Qed.

Definition test_small n :=
  forallb (fun d=>(d=?4) || (d*S (peak (n-1-d)) <? peak n)) (seq 0 6).

Lemma initial n : 20<=n -> n<26 -> test_small n=true.
Proof.
  intros low high. assert (n=20 \/ n=21 \/ n=22 \/ n=23 \/ n=24 \/ n=25) as cases by lia.
  destruct cases as [ -> | [ -> | [ -> | [ -> | [ -> | -> ] ] ] ] ];vm_compute;reflexivity.
Qed.

Theorem unique n : 20<=n -> strict n.
Proof.
  induction n as [n ih] using lt_wf_ind. intros low k d weight other.
  destruct (le_dec 6 d) as [large|small].
  - rewrite <-weight. exact (split_large k large).
  - destruct (lt_dec n 26) as [early|late].
    + pose proof (initial low early) as row.
      unfold test_small in row. rewrite forallb_forall in row.
      specialize (row d ltac:(apply in_seq;lia)).
      rewrite (proj2 (Nat.eqb_neq _ _) other) in row.
      replace (n-1-d) with k in row by lia. exact (proj1 (Nat.ltb_lt _ _) row).
    + pose proof (@force k ltac:(lia) (ih k ltac:(lia) ltac:(lia))) as shift.
      pose proof (ih (n-5) ltac:(lia) ltac:(lia) (k-5) d ltac:(lia) other) as gap.
      pose proof (@upper n (n-5) 4 ltac:(lia)) as candidate.
      rewrite shift. nia.
Qed.

Theorem period n : 15<=n -> peak (n+5)=4*S (peak n).
Proof.
  intro start. rewrite (@force (n+5) ltac:(lia) (@unique (n+5) ltac:(lia))).
  now rewrite Nat.add_sub.
Qed.

Lemma last_exception : peak (14+5)<>4*S (peak 14).
Proof. vm_compute. discriminate. Qed.

Theorem geometric n q : 15<=n ->
  3*peak (n+5*q)+4=4^q*(3*peak n+4).
Proof.
  intro start. induction q as [|q ih].
  - replace (n+5*0) with n by lia. rewrite Nat.pow_0_r. lia.
  - replace (n+5*S q) with (n+5*q+5) by lia.
    rewrite period by lia. rewrite Nat.pow_succ_r'. nia.
Qed.

Print Assumptions split_large.
Print Assumptions force.
Print Assumptions initial.
Print Assumptions unique.
Print Assumptions period.
Print Assumptions last_exception.
Print Assumptions geometric.
