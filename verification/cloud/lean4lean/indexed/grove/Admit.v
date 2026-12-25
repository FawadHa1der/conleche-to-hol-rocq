(** Exact declaration and query-checking cost for the entire grammar.
    The largest type compared governs fuel, even when the public
    query, both headers and the inner declaration remain fixed. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require AtomCost BottomCost BottomCompare BottomCheck BottomAdmit DLeafSimple DLeafMachine AtomProof.
From Least Require Domain DoubleRun.
From Weave Require Import Witness.
From Weave Require Pair PairCert Iter.
From Chord Require Triple.
From Grove Require Tower.
From Grove Require Import Forest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Fixpoint height n q:=match q with
  | num r=>match r with 0=>0|_=>n end
  | join l r=>Nat.max (S (S n)) (Nat.max (height (S n) l) (height n r))
  end.
Fixpoint peak x:=match x with
  | base=>0
  | push q y=>Nat.max (height 0 q) (peak y)
  end.
Definition toll h:=S (h-5).

Lemma step n G k :
  BottomCost.analyze (level n::level (S n)::G) (Triple.iter (S k) (var 1) (var 0))=
    (toll n,AtomCost.returns (level n)).
Proof.
  induction k as [|k ih].
  - change (BottomCost.supplied (level n) (level n) (0,AtomCost.returns (level n))
      =(toll n,AtomCost.returns (level n))).
    unfold BottomCost.supplied. cbn [snd fst].
    rewrite Tower.bill,(proj2 (BottomCompare.agrees _ _) eq_refl). reflexivity.
  - change (BottomCost.apply_cost (0,AtomCost.returns (level (S n)))
      (BottomCost.analyze (level n::level (S n)::G) (Triple.iter (S k) (var 1) (var 0)))
      =(toll n,AtomCost.returns (level n))). rewrite ih.
    change (BottomCost.supplied (level n) (level n) (toll n,AtomCost.returns (level n))
      =(toll n,AtomCost.returns (level n))).
    unfold BottomCost.supplied. cbn [snd fst].
    rewrite Tower.bill,(proj2 (BottomCompare.agrees _ _) eq_refl).
    unfold toll. rewrite Nat.max_id. reflexivity.
Qed.

Lemma numeral n G k :
  BottomCost.analyze G (compile n (num k))=(toll (height n (num k)),AtomCost.returns (level (S (S n)))).
Proof.
  destruct k as [|k];[reflexivity|].
  change (AtomCost.bind_cost (level (S n)) (AtomCost.bind_cost (level n)
     (BottomCost.analyze (level n::level (S n)::G) (Triple.iter (S k) (var 1) (var 0))))=
       (toll n,AtomCost.returns (level (S (S n))))).
  rewrite step. reflexivity.
Qed.

Lemma supply n u v :
  BottomCost.apply_cost (u,AtomCost.returns (level (S n))) (v,AtomCost.returns (level n))=
    (Nat.max u (Nat.max v (toll n)),AtomCost.returns (level n)).
Proof.
  cbn [BottomCost.apply_cost level BottomCost.supplied fst snd].
  rewrite Tower.bill,(proj2 (BottomCompare.agrees _ _) eq_refl).
  unfold toll. f_equal. lia.
Qed.

Lemma block_cost n G q :
  BottomCost.analyze G (compile n q)=(toll (height n q),AtomCost.returns (level (S (S n)))).
Proof.
  induction q as [k|l il r ir] in n|-*;[apply numeral|].
  cbn [compile BottomCost.analyze]. rewrite il,ir,supply.
  f_equal. cbn [height]. unfold toll. lia.
Qed.

Lemma term_cost x :
  BottomCost.analyze [op] (term x)=
    (match x with base=>0 | _=>toll (peak x) end,AtomCost.returns op).
Proof.
  induction x as [|q x ih];[reflexivity|].
  cbn [term BottomCost.analyze]. rewrite block_cost,ih.
  change op with (level 1). rewrite supply. f_equal.
  destruct x;cbn [peak];unfold toll;lia.
Qed.

Lemma analysis x :
  BottomCost.analyze [op] (top x)=(toll (peak x),AtomCost.returns b).
Proof.
  unfold top. cbn [BottomCost.analyze]. rewrite term_cost.
  change (BottomCost.apply_cost
     (match x with base=>0 | _=>toll (peak x) end,AtomCost.returns (level 1))
     (1,AtomCost.returns (level 0))=(toll (peak x),AtomCost.returns (level 0))).
  rewrite supply. destruct x;[reflexivity|]. f_equal. unfold toll. lia.
Qed.

Theorem typed x : derives [op] (top x) b.
Proof. apply AtomProof.of_synth. rewrite <-BottomCost.source,analysis. reflexivity. Qed.

Theorem scope x : Arrows.scoped 1 (top x).
Proof. exact (DLeafMachine.scope (typed x)). Qed.

Lemma charge x : Pair.charge b op b Iter.pass (top x) [] id=2+(peak x-5).
Proof.
  unfold Pair.charge,Pair.bill,Domain.bill,BottomAdmit.budget.
  change (BottomCost.analyze [] (lam op (top x))) with
    (AtomCost.bind_cost op (BottomCost.analyze [op] (top x))).
  rewrite analysis.
  change (Nat.max (Nat.max 2 (Nat.max 2 (Nat.max (S (toll (peak x))) 2))) 2=2+(peak x-5)).
  unfold toll. lia.
Qed.

Theorem exact x f : Pair.executes b op b Iter.pass (top x) [] id f <-> 2+(peak x-5)<=f.
Proof.
  rewrite PairCert.exact,charge. split;[tauto|intro le].
  exact (conj le (conj Iter.inner (conj (typed x) Witness.typed))).
Qed.

Lemma block_size n q : S (DoubleRun.size (compile n q))=cost q.
Proof.
  induction q as [k|l il r ir] in n|-*;cbn [compile cost DoubleRun.size].
  - rewrite Triple.numeral_size. lia.
  - specialize (il (S n)). specialize (ir n). lia.
Qed.

Theorem linear x : DoubleRun.size (top x)=size x.
Proof.
  induction x as [|q x ih];[reflexivity|].
  unfold top in *. cbn [DoubleRun.size term size] in *.
  pose proof (block_size 0 q). lia.
Qed.

Lemma height_bound n q r : good r q ->
  2*r+4<=cost q /\ (2*r+4)*height n q<=(2*r+4)*n+cost q.
Proof.
  induction q as [k|l il u iu] in n|-*.
  - cbn [good height cost]. destruct k;nia.
  - intros [gl gu]. specialize (il (S n) gl). specialize (iu n gu).
    cbn [height cost].
    nia.
Qed.

Theorem capacity x r : valid r x -> (2*r+4)*peak x+4<=size x.
Proof.
  induction x as [|q x ih];[cbn;lia|].
  intros [g valid]. specialize (ih valid).
  pose proof (@height_bound 0 q r g). cbn [size peak].
  destruct (Nat.max_spec (height 0 q) (peak x)) as [[_ eq]|[_ eq]];rewrite eq;lia.
Qed.

Theorem small x f : valid 2 x -> size x<=34 ->
  (Pair.executes b op b Iter.pass (top x) [] id f <-> 2<=f).
Proof.
  intros ok bound. rewrite exact. pose proof (@capacity x 2 ok). lia.
Qed.

Print Assumptions step.
Print Assumptions numeral.
Print Assumptions supply.
Print Assumptions block_cost.
Print Assumptions term_cost.
Print Assumptions analysis.
Print Assumptions typed.
Print Assumptions scope.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions block_size.
Print Assumptions linear.
Print Assumptions height_bound.
Print Assumptions capacity.
Print Assumptions small.
