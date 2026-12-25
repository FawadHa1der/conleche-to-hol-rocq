(** Three Church numerals over successive endomorphism types.
    All numerals share a single free function in the final application. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require AtomCost BottomCost BottomCompare BottomAdmit DLeafSimple DLeafMachine AtomProof.
From Least Require Domain DoubleRun.
From Weave Require Import Witness.
From Weave Require Pair PairCert Iter.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Fixpoint iter k (u y:tm tree) :=
  match k with 0=>y | S n=>Arrows.app u (iter n u y) end.
Definition num (a:tree) k := lam (arr a a) (lam a (iter k (var 1) (var 0))).
Definition hi:=arr op op.
Definition transform i j k:=Arrows.app (Arrows.app (num hi i) (num op j)) (num b k).
Definition top i j k:=Arrows.app (Arrows.app (transform i j k) (var 0)) id.

Lemma steps G a k : BottomCompare.bill a a=1 ->
  BottomCost.analyze (a::arr a a::G) (iter k (var 1) (var 0))=
    (match k with 0=>0 | S _=>1 end,AtomCost.returns a).
Proof.
  intro bill. induction k as [|k ih];[reflexivity|].
  cbn [iter BottomCost.analyze]. rewrite ih.
  change (BottomCost.supplied a a (match k with 0=>0 | S _=>1 end,AtomCost.returns a)=(1,AtomCost.returns a)).
  unfold BottomCost.supplied. cbn [fst snd].
  rewrite bill,(proj2 (BottomCompare.agrees a a) eq_refl).
  destruct k;reflexivity.
Qed.

Lemma numeral G a k : BottomCompare.bill a a=1 ->
  BottomCost.analyze G (num a k)=(1,AtomCost.returns (arr (arr a a) (arr a a))).
Proof.
  intro bill. unfold num. cbn [BottomCost.analyze].
  rewrite (@steps G a k bill). destruct k;reflexivity.
Qed.

Lemma analysis i j k : BottomCost.analyze [op] (top i j k)=(1,AtomCost.returns b).
Proof.
  unfold top,transform. cbn [BottomCost.analyze].
  rewrite !numeral by reflexivity. reflexivity.
Qed.

Lemma typed i j k : derives [op] (top i j k) b.
Proof. apply AtomProof.of_synth. rewrite <-BottomCost.source,analysis. reflexivity. Qed.

Lemma scope i j k : Arrows.scoped 1 (top i j k).
Proof. exact (DLeafMachine.scope (typed i j k)). Qed.

Lemma charge i j k : Pair.charge b op b Iter.pass (top i j k) [] id=2.
Proof.
  unfold Pair.charge,Pair.bill,Domain.bill,BottomAdmit.budget.
  change (BottomCost.analyze [] (lam op (top i j k))) with
    (AtomCost.bind_cost op (BottomCost.analyze [op] (top i j k))).
  rewrite analysis. reflexivity.
Qed.

Theorem exact i j k f : Pair.executes b op b Iter.pass (top i j k) [] id f <-> 2<=f.
Proof.
  rewrite PairCert.exact,charge. split;[tauto|intro le].
  exact (conj le (conj Iter.inner (conj (typed i j k) Witness.typed))).
Qed.

Lemma numeral_size a n : DoubleRun.size (num a n)=2*n+3.
Proof.
  assert (eq:DoubleRun.size (iter n (var 1) (var 0))=2*n+1).
  { induction n as [|n ih];[reflexivity|].
    cbn [iter DoubleRun.size]. lia. }
  unfold num. cbn [DoubleRun.size]. lia.
Qed.

Theorem linear i j k : DoubleRun.size (top i j k)=2*(i+j+k)+16.
Proof. unfold top,transform,id. cbn [DoubleRun.size]. rewrite !numeral_size. lia. Qed.

Print Assumptions steps.
Print Assumptions numeral.
Print Assumptions analysis.
Print Assumptions typed.
Print Assumptions scope.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions numeral_size.
Print Assumptions linear.
