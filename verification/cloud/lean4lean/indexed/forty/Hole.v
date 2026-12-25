(** A necessary test for a singleton score under an operand budget.
    Allow every target below the mixed-input cap without recursively
    testing how to make those inputs. Above it, a gate of arity k must
    repeat the same score, so its predecessor is determined. *)
From Stdlib Require Import Arith NArith List Bool Lia.
From Slots Require Import Peak.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Inductive feasible : nat -> nat -> Prop :=
| unit : forall c, feasible c 1
| blend : forall c d k, 1<=k -> k<=c ->
    d<=S ((k-1)*peak (c-k)+peak (c-k-1)) -> feasible c d
| uniform : forall c k x, 1<=k -> k<=c -> feasible (c-k) x ->
    feasible c (S (k*x)).

Lemma upper c d : feasible c d -> d<=peak c.
Proof.
  induction 1 as [c|c d k pos len cap|c k x pos len prev ih].
  - exact (@mono 0 c (Nat.le_0_l _)).
  - pose proof (step (c-k) k) as next.
    replace (c-k+k) with c in next by lia.
    pose proof (@mono (c-k-1) (c-k) ltac:(lia)). nia.
  - pose proof (step (c-k) k) as next.
    replace (c-k+k) with c in next by lia. nia.
Qed.

Definition mixed c k :=
  N.succ (N.of_nat (k-1)*binary (c-k)+binary (c-k-1)).

(** Depth zero falls back to just the peak. The two outer tests
    avoid descending below an impossible upper bound or a cost
    which cannot be divided exactly by the selected arity. *)
Fixpoint possible fuel c (d:N) :=
  if N.leb d (binary c) then
    match fuel with
    | 0=>true
    | S f=>if N.eqb d 1 then true else
      existsb (fun k=>
        if N.leb d (mixed c k) then true else
        let x:=(N.pred d/N.of_nat k)%N in
        if N.eqb d (N.succ (N.of_nat k*x))
        then possible f (c-k) x else false) (seq 1 c)
    end
  else false.

Lemma ceiling c d : feasible c d -> N.leb (N.of_nat d) (binary c)=true.
Proof.
  intros hit. apply N.leb_le. rewrite <-binary_ok. pose proof (upper hit). lia.
Qed.

Lemma bounded c d k : d<=S ((k-1)*peak (c-k)+peak (c-k-1)) ->
  N.leb (N.of_nat d) (mixed c k)=true.
Proof.
  intro bound. apply N.leb_le. unfold mixed. rewrite <-!binary_ok.
  rewrite <-Nat2N.inj_mul,<-Nat2N.inj_add,<-Nat2N.inj_succ. lia.
Qed.

Lemma back k x : 1<=k ->
  (N.pred (N.of_nat (S (k*x)))/N.of_nat k)%N=N.of_nat x.
Proof.
  intro pos. rewrite Nat2N.inj_succ,N.pred_succ,Nat2N.inj_mul,N.mul_comm.
  apply N.div_mul. lia.
Qed.

Theorem sound fuel c d : feasible c d -> possible fuel c (N.of_nat d)=true.
Proof.
  induction fuel as [|f ih] in c,d|-*;intro hit;cbn [possible];rewrite (ceiling hit);[reflexivity|].
  destruct hit as [c|c d k pos width cap|c k x pos width prev];[reflexivity| |].
  - destruct (N.eqb _ _);[reflexivity|]. apply existsb_exists.
    exists k. split;[apply in_seq;lia|]. now rewrite (@bounded c d k cap).
  - destruct (N.eqb _ _);[reflexivity|]. apply existsb_exists.
    exists k. split;[apply in_seq;lia|].
    destruct (N.leb _ _);[reflexivity|].
    rewrite (@back k x pos),Nat2N.inj_succ,Nat2N.inj_mul,N.eqb_refl.
    now apply ih.
Qed.

Example excludes : possible 7 30 99999%N=false.
Proof. vm_compute. reflexivity. Qed.

Theorem impossible d : N.of_nat d=99999%N -> ~feasible 30 d.
Proof.
  intros eq hit. pose proof (@sound 7 30 d hit) as ok.
  rewrite eq,excludes in ok. discriminate.
Qed.

Print Assumptions upper.
Print Assumptions ceiling.
Print Assumptions bounded.
Print Assumptions back.
Print Assumptions sound.
Print Assumptions excludes.
Print Assumptions impossible.
