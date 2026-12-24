(** Dynamic programming for the greatest number of continuations at
    fixed syntax size. Previous answers are stored in reverse order.
    With a budget S n, reserve one unit for a new declaration. Its
    body together with the old table may cost n-i, leaving i uses
    of the new name in the query. *)
From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import WhnfPolicy.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Fixpoint best d (xs:list nat) :=
  match xs with
  | []=>0
  | x::ys=>Nat.max (d*S x) (best (S d) ys)
  end.
Fixpoint answers n :=
  match n with
  | 0=>[0]
  | S m=>let xs:=answers m in best 0 xs::xs
  end.
Definition peak n := hd 0 (answers n).

Lemma length_answers n : length (answers n)=S n.
Proof. induction n;[reflexivity|exact (f_equal S IHn)]. Qed.

Lemma position n i : i<=n -> nth i (answers n) 0=peak (n-i).
Proof.
  induction n as [|n ih] in i|-*;destruct i as [|i];intros le;try reflexivity;[lia|].
  exact (ih i ltac:(lia)).
Qed.

Lemma test xs i d : i<length xs -> (d+i)*S (nth i xs 0)<=best d xs.
Proof.
  induction xs as [|x xs ih] in i,d|-*;cbn [length];intro le;[lia|].
  cbn [best]. destruct i as [|i].
  - rewrite Nat.add_0_r. apply Nat.le_max_l.
  - replace (d+S i) with (S d+i) by lia.
    eapply Nat.le_trans;[exact (ih i (S d) ltac:(lia))|apply Nat.le_max_r].
Qed.

Lemma attains xs d : 0<length xs ->
  exists i,i<length xs /\ best d xs=(d+i)*S (nth i xs 0).
Proof.
  induction xs as [|x xs ih] in d|-*;cbn [length];intro live;[lia|].
  cbn [best]. destruct (le_dec (best (S d) xs) (d*S x)) as [first|later].
  - exists 0. split;[lia|now rewrite Nat.add_0_r,Nat.max_l].
  - assert (ok:0<length xs) by (destruct xs;cbn [length best] in *;lia).
    destruct (ih (S d) ok) as [i [fit yes]]. exists (S i).
    split;[lia|]. rewrite Nat.max_r by lia. replace (d+S i) with (S d+i) by lia. exact yes.
Qed.

Lemma upper n k d : S k+d<=n -> d*S (peak k)<=peak n.
Proof.
  destruct n as [|n];intro fit;[lia|].
  pose proof (@test (answers n) (n-k) 0 ltac:(rewrite length_answers;lia)) as hit.
  rewrite position in hit by lia.
  replace (n-(n-k)) with k in hit by lia.
  eapply Nat.le_trans;[|exact hit]. apply Nat.mul_le_mono_r. lia.
Qed.

Lemma witness n : exists k d,k+d=n /\ peak (S n)=d*S (peak k).
Proof.
  destruct (@attains (answers n) 0 ltac:(rewrite length_answers;lia)) as [i [le yes]].
  rewrite length_answers in le. rewrite position in yes by lia.
  exists (n-i),i. split;[lia|exact yes].
Qed.

Lemma forty : peak 40<normal_whnf_rounds.
Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.

Lemma crossing : normal_whnf_rounds<=peak 41 /\ peak 41<eager_whnf_rounds.
Proof. split;[apply Nat.leb_le|apply Nat.ltb_lt];vm_compute;reflexivity. Qed.

Lemma numeric : peak 40=N.to_nat 96596 /\ peak 41=N.to_nat 128340.
Proof. split;apply Nat.eqb_eq;vm_compute;reflexivity. Qed.

Print Assumptions length_answers.
Print Assumptions position.
Print Assumptions test.
Print Assumptions attains.
Print Assumptions upper.
Print Assumptions witness.
Print Assumptions forty.
Print Assumptions crossing.
Print Assumptions numeric.
