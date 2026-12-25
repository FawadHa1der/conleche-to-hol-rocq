(** A binary forwarding row of score x has shifted price x+1.
    Binary inputs add in this representation. Unary rows add one.
    Keep scores unshifted for the weighted demand calculation. *)
From Stdlib Require Import List Arith Bool NArith Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement.
From Zeta Require Enumerate Demand.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint peak (c:nat) : N :=
  match c with
  | 0=>1%N
  | 1=>2%N
  | S (S n)=> (1 + 2 * peak n)%N
  end.

Lemma grows c : (N.succ (peak c)<=peak (S c))%N.
Proof.
  enough ((N.succ (peak c)<=peak (S c))%N /\ (N.succ (peak (S c))<=peak (S (S c)))%N) by tauto.
  induction c as [|c [ih ih']];[split;reflexivity|].
  split;[exact ih'|]. change (N.succ (1+2*peak c)<=1+2*peak (S c))%N. lia.
Qed.

Lemma monotone c b : c<=b -> (peak c<=peak b)%N.
Proof.
  induction 1;[reflexivity|]. pose proof (grows m). lia.
Qed.

Lemma gate c k : k<=2 ->
  (N.succ (N.of_nat k * peak c)<=peak (k+c))%N.
Proof.
  intro le. destruct k as [|[|[|k]]];[exact (@monotone 0 c (Nat.le_0_l _))| | |lia].
  - rewrite N.mul_1_l. apply grows.
  - change (N.succ (2*peak c)<=1+2*peak c)%N. lia.
Qed.

Lemma charge ss w c : (forall x,In x ss -> (N.of_nat x<=peak c)%N) ->
  (N.of_nat (pay ss w)<=N.of_nat (length w)*peak c)%N.
Proof.
  intro cap. induction w as [|i w ih];[reflexivity|].
  cbn [pay length]. rewrite Nat2N.inj_add,Nat2N.inj_succ,N.mul_succ_l.
  destruct (lt_dec i (length ss)).
  - pose proof (cap _ (nth_In ss 0 l)). lia.
  - rewrite nth_overflow by lia. lia.
Qed.

Theorem upper gs : Enumerate.wide 2 gs ->
  forall x,In x (scores gs) -> (N.of_nat x<=peak (expense gs))%N.
Proof.
  induction 1 as [|w gs width old ih];[intros x []|].
  intros x hit. rewrite Enumerate.spent. cbn [scores] in hit.
  apply in_app_or in hit as [mem|[<-|[]]].
  - eapply N.le_trans;[exact (ih _ mem)|apply monotone;lia].
  - rewrite Nat2N.inj_succ. eapply N.le_trans;[|exact (@gate (expense gs) _ width)].
    apply (proj1 (N.succ_le_mono _ _)). now apply charge.
Qed.

Theorem ceiling gs c ws d : Enumerate.wide 2 gs -> expense gs<=c ->
  Demand.bill (scores gs) ws d -> (d<=Demand.total ws * peak c)%N.
Proof.
  intros width room bill. apply (Demand.maximum bill).
  intros x mem. eapply N.le_trans;[exact (upper width x mem)|now apply monotone].
Qed.

Print Assumptions grows.
Print Assumptions monotone.
Print Assumptions gate.
Print Assumptions charge.
Print Assumptions upper.
Print Assumptions ceiling.
