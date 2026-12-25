(** Extremal expansion count at a fixed total operand budget.
    A free nullary gate supplies cost 1. Two slots can double and
    increment, three can triple and increment. From eight slots
    onward a final triple is optimal. At seven, doubling wins. *)
From Stdlib Require Import Arith Lia NArith.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint peak (c:nat) : nat :=
  match c with
  | 0=>1 | 1=>2 | 2=>3 | 3=>5 | 4=>7 | 5=>11 | 6=>16 | 7=>23
  | S (S (S i))=>S (3*peak i)
  end.

Lemma recurrence c : 5<=c -> peak (c+3)=S (3*peak c).
Proof.
  intro lo. rewrite Nat.add_comm.
  do 5 (destruct c as [|c];[lia|]). reflexivity.
Qed.

(** The same induction handles a last gate of arity one or two.
    Shifting both budgets by three multiplies the previous gap. *)
Lemma short c : S (peak c)<=peak (c+1) /\ S (2*peak c)<=peak (c+2).
Proof.
  induction c as [c ih] using lt_wf_ind.
  do 8 (destruct c as [|c];[vm_compute;lia|]).
  set (i:=S (S (S (S (S c))))).
  assert (lo:5<=i) by (unfold i;lia).
  change (S (peak (3+i))<=peak (3+i+1) /\ S (2*peak (3+i))<=peak (3+i+2)).
  specialize (ih i ltac:(unfold i;lia)).
  replace (3+i+1) with (i+1+3) by lia.
  replace (3+i+2) with (i+2+3) by lia.
  rewrite (Nat.add_comm 3 i),!recurrence by lia. lia.
Qed.

Lemma triple c : S (3*peak c)<=peak (c+3).
Proof.
  destruct (le_dec 5 c) as [lo|].
  - now rewrite recurrence.
  - do 5 (destruct c as [|c];[vm_compute;lia|]). lia.
Qed.

Theorem mono c d : c<=d -> peak c<=peak d.
Proof.
  induction 1;[reflexivity|].
  pose proof (proj1 (short m)) as next. rewrite Nat.add_1_r in next. lia.
Qed.

(** Four slots are dominated by two doubles. With at least five
    slots, a final triple after the smaller gate suffices. *)
Theorem step c k : S (k*peak c)<=peak (c+k).
Proof.
  induction k as [k ih] using lt_wf_ind.
  destruct k as [|[|[|[|[|k]]]]].
  - exact (@mono 0 (c+0) (Nat.le_0_l _)).
  - rewrite Nat.mul_1_l. exact (proj1 (short c)).
  - exact (proj2 (short c)).
  - apply triple.
  - pose proof (proj2 (short c)).
    pose proof (proj2 (short (c+2))) as twice.
    replace (c+2+2) with (c+4) in twice by lia. lia.
  - specialize (ih (S (S k)) ltac:(lia)).
    replace (c+S (S (S (S (S k))))) with (c+S (S k)+3) by lia.
    pose proof (triple (c+S (S k))). nia.
Qed.

Theorem optimal c : c=0 \/ exists i k,
  c=i+k /\ 0<k /\ k<=3 /\ peak c=S (k*peak i).
Proof.
  destruct c as [|c];[now left|]. right.
  destruct c as [|[|[|[|[|[|[|c]]]]]]].
  - exists 0,1. repeat split;lia.
  - exists 0,2. repeat split;lia.
  - exists 1,2. repeat split;lia.
  - exists 2,2. repeat split;lia.
  - exists 3,2. repeat split;lia.
  - exists 3,3. repeat split;lia.
  - exists 5,2. repeat split;lia.
  - exists (5+c),3. split;[lia|]. split;[lia|]. split;[lia|].
    replace (S (S (S (S (S (S (S (S c)))))))) with (5+c+3) by lia.
    apply recurrence. lia.
Qed.

(** Evaluate the recurrence in binary. This avoids expanding a
    million unary successors when checking the concrete budgets. *)
Fixpoint binary (c:nat) : N :=
  match c with
  | 0=>1%N | 1=>2%N | 2=>3%N | 3=>5%N | 4=>7%N | 5=>11%N | 6=>16%N | 7=>23%N
  | S (S (S i))=>N.succ (3*binary i)
  end.

Lemma binary_ok c : N.of_nat (peak c)=binary c.
Proof.
  induction c as [c ih] using lt_wf_ind.
  do 8 (destruct c as [|c];[reflexivity|]).
  set (i:=S (S (S (S (S c))))).
  change (N.of_nat (S (3*peak i))=N.succ (3*binary i)).
  rewrite Nat2N.inj_succ,Nat2N.inj_mul,(ih i ltac:(unfold i;lia)). reflexivity.
Qed.

Example normal : N.of_nat (peak 30)=108256%N.
Proof. rewrite binary_ok. reflexivity. Qed.

Example below : N.of_nat (peak 29)=75451%N.
Proof. rewrite binary_ok. reflexivity. Qed.

Example eager : N.of_nat (peak 37)=1387651%N.
Proof. rewrite binary_ok. reflexivity. Qed.

Example under : N.of_nat (peak 36)=974308%N.
Proof. rewrite binary_ok. reflexivity. Qed.

Print Assumptions recurrence.
Print Assumptions short.
Print Assumptions triple.
Print Assumptions mono.
Print Assumptions step.
Print Assumptions optimal.
Print Assumptions binary_ok.
Print Assumptions normal.
Print Assumptions below.
Print Assumptions eager.
Print Assumptions under.
