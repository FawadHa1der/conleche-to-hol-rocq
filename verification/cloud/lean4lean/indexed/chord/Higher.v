(** Repeating the same higher-order squaring operator. The two
    reduction modes cross their round limits at the same index. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows BottomWorld BottomView.
From Joint Require AtomCost BottomCost BottomAdmit DLeafSimple DLeafMachine AtomProof BottomRawInfer.
From Front Require Import HeadStep HeadScan.
From Front Require HeadExact.
From Count Require Limits.
From Live Require Twins.
From Least Require Domain DoubleRun.
From Weave Require Import Witness.
From Weave Require Pair PairCert Iter.
From Chord Require Triple Action Growth Execute.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.
Local Abbreviation derives := (Arrows.typed (DLeafSimple.compatible bit)).

Definition h n:=Triple.iter n (Triple.num op 2) (Triple.num b 2).
Definition top n:=Arrows.app (Arrows.app (h n) (var 0)) id.
Definition table n:=Execute.install (top n).
Definition rounds n:=2^(2^n)+2.
Definition depth n:=2^(S n)+2.

Lemma powers n : BottomCost.analyze [op] (h n)=(1,AtomCost.returns Triple.hi).
Proof.
  induction n as [|n ih];[reflexivity|].
  change (BottomCost.apply_cost (BottomCost.analyze [op] (Triple.num op 2))
    (BottomCost.analyze [op] (h n))=(1,AtomCost.returns Triple.hi)).
  now rewrite ih.
Qed.

Lemma analysis n : BottomCost.analyze [op] (top n)=(1,AtomCost.returns b).
Proof. unfold top. cbn [BottomCost.analyze]. now rewrite powers. Qed.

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

Theorem linear n : DoubleRun.size (top n)=8*n+12.
Proof.
  assert (eq:DoubleRun.size (h n)=8*n+7).
  { induction n as [|n ih];[reflexivity|].
    change (S (7+DoubleRun.size (h n))=8*S n+7). lia. }
  change (S (S (DoubleRun.size (h n)+1)+2)=8*n+12). lia.
Qed.

Lemma action n : Action.acts (Arrows.app (h n) (var 0)) (Growth.sum 2 n) (2^(2^n)).
Proof.
  pose proof (@Growth.tower n 2 2 ltac:(lia) _ _ _ Action.variable) as use.
  now rewrite Nat.add_0_r,Nat.mul_1_r in use.
Qed.

Lemma fuel n : Growth.sum 2 n+3=depth n.
Proof.
  unfold depth. induction n as [|n ih];[reflexivity|].
  rewrite Nat.pow_succ_r'. cbn [Growth.sum]. lia.
Qed.

Theorem method n mode ps g f p :
  whnf_method (checker_mode mode f (table n) ps) g (Pair.query p)=
  if (rounds n<=?whnf_round_limit mode) && (depth n<=?f)
  then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite <-fuel. destruct f as [|f].
  - rewrite (proj2 (Nat.leb_gt (Growth.sum 2 n+3) 0) ltac:(lia)),andb_false_r. reflexivity.
  - exact (@Execute.rounds _ _ _ mode ps g (S f) (whnf_round_limit mode) (body p)
      (action n) (scope n)).
Qed.

Theorem public n ps g f p :
  whnf f (table n) ps g (Pair.query p)=
  if (rounds n<=?whnf_round_limit NormalReduction) && (depth n<=?f)
  then Accept (body id) else Decline OutOfFuel.
Proof.
  rewrite <-(@method n NormalReduction ps g f p).
  destruct f as [|f];[reflexivity|]. change (Pair.query p) with (HeadScan.wrap [Twins.c;Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Lemma monotone i j : i<=j -> rounds i<=rounds j.
Proof.
  intro le. unfold rounds. apply Nat.add_le_mono_r,Nat.pow_le_mono_r;[lia|].
  apply Nat.pow_le_mono_r;lia.
Qed.

Lemma small mode : rounds 4<=whnf_round_limit mode.
Proof.
  unfold rounds. rewrite <-Nat.compare_le_iff, !Nat2N.inj_compare,N.compare_le_iff,
    Nat2N.inj_add,Nat2N.inj_pow.
  destruct mode;cbn [whnf_round_limit];rewrite ?Limits.normal_cost,?Limits.eager_cost;vm_compute;easy.
Qed.

Lemma large mode : whnf_round_limit mode<rounds 5.
Proof.
  unfold rounds. rewrite <-Nat.compare_lt_iff, !Nat2N.inj_compare,N.compare_lt_iff,
    Nat2N.inj_add,Nat2N.inj_pow.
  destruct mode;cbn [whnf_round_limit];rewrite ?Limits.normal_cost,?Limits.eager_cost;vm_compute;easy.
Qed.

Theorem cutoff mode n : rounds n<=whnf_round_limit mode <-> n<=4.
Proof.
  split.
  - intro ok. destruct (le_dec 5 n) as [ge|lt];[|lia].
    exact (False_rect _ (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ (large mode)
      (Nat.le_trans _ _ _ (monotone ge) ok)))).
  - intro le. exact (Nat.le_trans _ _ _ (monotone le) (small mode)).
Qed.

Print Assumptions powers.
Print Assumptions analysis.
Print Assumptions typed.
Print Assumptions scope.
Print Assumptions charge.
Print Assumptions exact.
Print Assumptions linear.
Print Assumptions action.
Print Assumptions fuel.
Print Assumptions method.
Print Assumptions public.
Print Assumptions monotone.
Print Assumptions small.
Print Assumptions large.
Print Assumptions cutoff.
