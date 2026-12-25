(** The policy window on the arithmetic model over every tree shape.
    The finite test reflects exact binary arithmetic. There is no
    saturation, fuel assumption, or unproved bound on intermediate
    powers. The operational statement additionally needs a semantics
    for the input, in particular when zero numerals are present. *)
From Stdlib Require Import List Arith Lia NArith Bool.
From LeanPort Require Import WhnfPolicy.
From Count Require Limits.
From Grove Require Import Forest.
From Grove Require BoundEnum.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint number q :=
  match q with
  | num n=>N.of_nat n
  | join l r=>(number r^number l)%N
  end.
Fixpoint calls x :=
  match x with
  | base=>1%N
  | push q y=>(number q*calls y)%N
  end.
Definition rounds x:=(calls x+2)%N.
Definition between x:=(100000<?rounds x)%N && (rounds x<=?1000000)%N.
Definition split x:=normal_whnf_rounds<uses x+2<=eager_whnf_rounds.

Lemma block_correct q : N.of_nat (value q)=number q.
Proof.
  induction q as [n|l ih r j];[reflexivity|].
  cbn [value number]. now rewrite Nat2N.inj_pow,ih,j.
Qed.

Lemma correct x : N.of_nat (uses x)=calls x.
Proof.
  induction x as [|q y ih];[reflexivity|].
  cbn [uses calls]. now rewrite Nat2N.inj_mul,block_correct,ih.
Qed.

Theorem reflect x : between x=true <-> split x.
Proof.
  unfold between,split,rounds. rewrite andb_true_iff,N.ltb_lt,N.leb_le.
  rewrite <-Nat.compare_lt_iff,<-Nat.compare_le_iff,!Nat2N.inj_compare,
    N.compare_lt_iff,N.compare_le_iff,Limits.normal_cost,Limits.eager_cost,
    Nat2N.inj_add,correct. reflexivity.
Qed.

Theorem singleton : filter between (BoundEnum.through 15)=[winner].
Proof. vm_compute. reflexivity. Qed.

Theorem exact x : size x<=34 -> (split x <-> x=winner).
Proof.
  intro small. pose proof (proj2 (BoundEnum.exact 15 x) small) as member.
  assert (equiv:split x <-> In x (filter between (BoundEnum.through 15))).
  { rewrite filter_In,reflect. tauto. }
  rewrite equiv,singleton. cbn [In]. intuition congruence.
Qed.

Theorem minimum x : split x ->
  34<=size x /\ (size x=34 <-> x=winner).
Proof.
  intro yes. assert (cost:size winner=34) by reflexivity.
  destruct (le_dec (size x) 34) as [small|large].
  - apply (exact x small) in yes. subst x. split;[exact (le_n _)|]. split;intros;reflexivity.
  - split;[lia|]. split;[lia|intros ->;reflexivity].
Qed.

Print Assumptions block_correct.
Print Assumptions correct.
Print Assumptions reflect.
Print Assumptions singleton.
Print Assumptions exact.
Print Assumptions minimum.
