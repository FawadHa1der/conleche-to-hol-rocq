(** Both local versions of the same two named calls return the
    identity. Each doubling adds one batch and repeats the previous
    work twice, independently of the raw argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple.
From Least Require DomainRun Compute DoubleCheck DoubleRun.
From Weave Require Import Witness.
From Weave Require PairCert FrameCost Prefix Iter Square.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition acts (q:tm tree):=forall y k, Prefix.trace k (body y) (body id) ->
  Prefix.trace (S k) (body (Arrows.app q y)) (body id).

Lemma pass : acts Iter.pass.
Proof.
  intros y k tr.
  exact (@Prefix.step k NameAnon BDefault (paint b) (EBVar 0) (body y) [] (body id) tr).
Qed.

Lemma applied p : acts (DomainRun.applied b Iter.pass p).
Proof.
  intros y k tr.
  exact (@Prefix.step k NameAnon BDefault (paint b) (body Iter.pass)
    (body p) [body y] (body id) tr).
Qed.

Lemma twice q y k : Prefix.trace k (body (Arrows.app q (Arrows.app q y))) (body id) ->
  Prefix.trace (S k) (body (Arrows.app (Arrows.app DoubleCheck.twice q) y)) (body id).
Proof.
  intro tr. exact (@Prefix.step k NameAnon BDefault (paint op)
    (body (lam b (Arrows.app (var 1) (Arrows.app (var 1) (var 0)))))
    (body q) [body y] _ tr).
Qed.

Lemma many q n y k : acts q -> Prefix.trace k (body y) (body id) ->
  Prefix.trace (DoubleRun.batches n+k)
    (body (Arrows.app (Arrows.sub 0 q (Square.power n)) y)) (body id).
Proof.
  intro one. induction n as [|n ih] in y,k|-*;intro tr.
  - exact (one y k tr).
  - cbn [DoubleRun.batches Nat.add]. rewrite <-Nat.add_assoc.
    exact (@twice (Arrows.sub 0 q (Square.power n)) y _ (ih _ _ (ih _ _ tr))).
Qed.

Theorem run q n : acts q ->
  Prefix.trace (DoubleRun.batches n) (body (Arrows.sub 0 q (Square.top n))) (body id).
Proof.
  intro one. rewrite <- (Nat.add_0_r (DoubleRun.batches n)). exact (@many q n id 0 one Iter.identity).
Qed.

Theorem inlined n p : Prefix.trace (2^S n)
    (body (PairCert.inline b op Iter.pass (Square.top n) p)) (body id).
Proof.
  rewrite <-DoubleRun.count.
  refine (@Prefix.step (DoubleRun.batches n) NameAnon BDefault (paint op) (body (Square.top n))
    (body (DomainRun.applied b Iter.pass p)) [] (body id) _).
  pose proof (@DomainRun.beta op (Square.top n) (DomainRun.applied b Iter.pass p)) as swap.
  unfold Domain.value in swap. rewrite swap. now apply run,applied.
Qed.

Lemma same n : Arrows.sub 0 Iter.pass (Square.power n)=DoubleCheck.power n.
Proof. induction n as [|n ih];[reflexivity|]. exact (f_equal (Arrows.app DoubleCheck.twice) ih). Qed.

Theorem contract G n p :
  Compute.need G (PairCert.contract Iter.pass (Square.top n) p)=2^S n /\
  Compute.output G (PairCert.contract Iter.pass (Square.top n) p)=body id.
Proof.
  rewrite <-DoubleRun.count. apply Iter.count.
  - change (derives G (Arrows.app (Arrows.sub 0 Iter.pass (Square.power n)) id) b).
    rewrite same. exact (DoubleCheck.compatible G n).
  - exact (@run Iter.pass n pass).
Qed.

Theorem inline G n p : derives G p b ->
  Compute.need G (PairCert.inline b op Iter.pass (Square.top n) p)=S (2^S n) /\
  Compute.output G (PairCert.inline b op Iter.pass (Square.top n) p)=body id.
Proof.
  intro arg. apply Iter.count;[|apply inlined].
  apply (@elimT _ _ op);[apply introT,FrameCost.weaken,Square.typed|].
  apply (@elimT _ _ b);[apply introT,FrameCost.weaken,Iter.inner|exact arg].
Qed.

Print Assumptions pass.
Print Assumptions applied.
Print Assumptions twice.
Print Assumptions many.
Print Assumptions run.
Print Assumptions inlined.
Print Assumptions same.
Print Assumptions contract.
Print Assumptions inline.
