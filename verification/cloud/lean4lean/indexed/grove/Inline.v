(** Total local cost for the same trees after unfolding or contracting
    both definitions. The first numeral batch is paid once and the
    argument cost is repeated r times, including no times at r = 0. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require DLeafSimple DLeafMachine AtomProof BottomCost.
From Least Require DomainRun Compute.
From Weave Require Import Witness.
From Weave Require PairCert Frame FrameCost Prefix Iter SquareCost.
From Chord Require Triple NumeralStep.
From Grove Require Measure Logical Admit.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition scale (r d:nat):=S (r*d).
Definition batches:=@Measure.height nat S scale 1.
Definition acts (t:tm tree) (d w:nat):=forall y k, Prefix.trace k (body y) (body id) ->
  Prefix.trace (d+k) (body (Arrows.app t y)) (body id).

Lemma iter r t y d w k : acts t d w -> Prefix.trace k (body y) (body id) ->
  Prefix.trace (r*d+k) (body (Triple.iter r t y)) (body id).
Proof.
  intros action start. induction r as [|r ih];[exact start|].
  change (Prefix.trace (d+r*d+k) (body (Arrows.app t (Triple.iter r t y))) (body id)).
  rewrite <-Nat.add_assoc. exact (action _ _ ih).
Qed.

Lemma any x : valid 0 x.
Proof.
  induction x as [|q x ih];[exact I|]. split;[|assumption].
  induction q;cbn [good];auto;lia.
Qed.

Theorem run x v : SquareCost.acts v ->
  Prefix.trace (batches x) (body (Arrows.app (Logical.fill v x) id)) (body id).
Proof.
  intro seed. assert (ok:acts (Logical.fill v x) (batches x) (uses x)).
  { refine (@Logical.input_ok nat S scale acts 0 _ _ x v 1 (any x) seed).
    - intros t s d w prior action y k tr. exact (prior (d+k) [body y] _ (action _ _ tr)).
    - intros a r _ u d w action y k tr.
      exact (@NumeralStep.zero a r _ u y _ (@iter r u y d w k action tr)). }
  rewrite <-Nat.add_0_r at 1. exact (ok _ _ Iter.identity).
Qed.

Lemma block G q : derives G (compile 0 q) (arr op op).
Proof.
  apply AtomProof.of_synth. rewrite <-BottomCost.source,Admit.block_cost. reflexivity.
Qed.

Lemma plug x p : Arrows.sub 0 p (term x)=Logical.fill p x.
Proof.
  induction x as [|q x ih];[reflexivity|]. cbn [term Arrows.sub Logical.fill].
  rewrite (@Frame.untouched (compile 0 q) p 0 (DLeafMachine.scope (block [] q))),ih. reflexivity.
Qed.

Lemma contracted G x : derives G (Arrows.app (Logical.fill Iter.pass x) id) b.
Proof.
  apply (@elimT _ _ b);[|apply introT,Arrows.lookup;reflexivity].
  induction x as [|q x ih].
  - apply introT,Arrows.lookup;reflexivity.
  - apply (@elimT _ _ op);[apply block|assumption].
Qed.

Theorem inlined x p : Prefix.trace (S (batches x))
    (body (PairCert.inline b op Iter.pass (top x) p)) (body id).
Proof.
  refine (@Prefix.step (batches x) NameAnon BDefault (paint op) (body (top x))
    (body (DomainRun.applied b Iter.pass p)) [] (body id) _).
  pose proof (@DomainRun.beta op (top x) (DomainRun.applied b Iter.pass p)) as swap.
  unfold Domain.value in swap. rewrite swap. unfold top. cbn [Arrows.sub].
  rewrite plug. exact (@run x _ (SquareCost.applied p)).
Qed.

Theorem contract G x p :
  Compute.need G (PairCert.contract Iter.pass (top x) p)=S (batches x) /\
  Compute.output G (PairCert.contract Iter.pass (top x) p)=body id.
Proof.
  change (PairCert.contract Iter.pass (top x) p) with
    (Arrows.app (Arrows.sub 0 Iter.pass (term x)) id).
  rewrite plug. exact (@Iter.count G _ _ (contracted G x) (@run x _ SquareCost.pass)).
Qed.

Theorem inline G x p : derives G p b ->
  Compute.need G (PairCert.inline b op Iter.pass (top x) p)=S (S (batches x)) /\
  Compute.output G (PairCert.inline b op Iter.pass (top x) p)=body id.
Proof.
  intro arg. apply Iter.count;[|apply inlined].
  apply (@elimT _ _ op);[apply introT,FrameCost.weaken,Admit.typed|].
  apply (@elimT _ _ b);[apply introT,FrameCost.weaken,Iter.inner|exact arg].
Qed.

Print Assumptions iter.
Print Assumptions any.
Print Assumptions run.
Print Assumptions block.
Print Assumptions plug.
Print Assumptions contracted.
Print Assumptions inlined.
Print Assumptions contract.
Print Assumptions inline.
