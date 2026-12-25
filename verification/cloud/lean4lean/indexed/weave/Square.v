(** An open endomorphism iterated by squaring. Only a linear prefix
    is visible before the first call through the free variable. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows ArrowMachine BottomWorld BottomView.
From Joint Require AtomCost BottomCost BottomAdmit DLeafSimple DLeafMachine AtomProof.
From Least Require Domain DoubleCheck DoubleRun.
From Weave Require Import Witness.
From Weave Require Pair PairCert Prefix Iter.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Fixpoint power n : tm tree :=
  match n with 0=>var 0 | S k=>Arrows.app DoubleCheck.twice (power k) end.
Definition top n:=Arrows.app (power n) id.
Fixpoint tail n (y:tm tree):=
  match n with 0=>y | S k=>tail k (Arrows.app (power k) y) end.

Lemma trace n y :
  Prefix.trace n (body (Arrows.app (power n) y)) (body (Arrows.app (var 0) (tail n y))).
Proof.
  induction n as [|n ih] in y|-*.
  - constructor. right. exists 0,[body y]. reflexivity.
  - exact (@Prefix.step n NameAnon BDefault (paint op)
      (body (lam b (Arrows.app (var 1) (Arrows.app (var 1) (var 0)))))
      (body (power n)) [body y] _ (ih (Arrows.app (power n) y))).
Qed.

Lemma powers n : BottomCost.analyze [op] (power (S n))=(1,AtomCost.returns op).
Proof. induction n as [|n ih];[reflexivity|]. change (BottomCost.apply_cost (BottomCost.analyze [op] DoubleCheck.twice) (BottomCost.analyze [op] (power (S n)))=(1,AtomCost.returns op)). now rewrite ih. Qed.

Lemma analysis n : BottomCost.analyze [op] (top n)=(1,AtomCost.returns b).
Proof. destruct n as [|n];[reflexivity|]. unfold top. cbn [BottomCost.analyze]. now rewrite powers. Qed.

Lemma typed n : derives [op] (top n) b.
Proof. apply AtomProof.of_synth. rewrite <-BottomCost.source,analysis. reflexivity. Qed.

Lemma scope n : Arrows.scoped 1 (top n).
Proof. exact (DLeafMachine.scope (typed n)). Qed.

Lemma charge n : Pair.charge b op b Iter.pass (top n) [] id=2.
Proof.
  unfold Pair.charge,Pair.bill,Domain.bill,BottomAdmit.budget.
  change (BottomCost.analyze [] (lam op (top n))) with
    (AtomCost.bind_cost op (BottomCost.analyze [op] (top n))).
  rewrite analysis. reflexivity.
Qed.

Theorem exact n f : Pair.executes b op b Iter.pass (top n) [] id f <-> 2<=f.
Proof.
  rewrite PairCert.exact,charge. split;[tauto|intro le].
  exact (conj le (conj Iter.inner (conj (typed n) Witness.typed))).
Qed.

Theorem linear n : DoubleRun.size (top n)=4+8*n.
Proof.
  assert (eq:DoubleRun.size (power n)=1+8*n).
  { induction n as [|n ih];[reflexivity|].
    change (S (7+DoubleRun.size (power n))=1+8*S n). lia. }
  change (S (DoubleRun.size (power n)+2)=4+8*n). lia.
Qed.

Print Assumptions trace.
Print Assumptions powers.
Print Assumptions analysis.
Print Assumptions typed.
Print Assumptions scope.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions linear.
