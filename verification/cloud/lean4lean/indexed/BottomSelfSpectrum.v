(** Joint rejection and repair thresholds. In this family the
    successful call can be arbitrarily slower than the rejected
    one, but at most 66 units faster. Every allowed pair occurs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

From Joint Require Import BottomSelfRaw BottomRawBound.

Lemma width a : 4*L a + 3 <= weight a /\ 4*R a + 3 <= weight a.
Proof.
  induction a as [i|x [xl xr] y [yl yr]].
  - now split.
  - change (L (arr x y)) with (S (L x)). change (R (arr x y)) with (S (R y)).
    cbn [weight]. lia.
Qed.

Lemma exposed a : L a <= self a+62.
Proof.
  induction a as [i|x ih y _];[change (0<=1+62);lia|].
  destruct (le_dec (weight (arr x y)) 256) as [small|big].
  - pose proof (width (arr x y)). rewrite compressed by exact small. lia.
  - rewrite missed by lia. change (L (arr x y)) with (S (L x)). lia.
Qed.

Lemma step x y : self (arr x y)<=S (Nat.max (self x) (self y)).
Proof.
  destruct (le_dec (weight (arr x y)) 256) as [small|big];
    [rewrite compressed by exact small|rewrite missed by lia];lia.
Qed.

Fixpoint comb (b:bool) n :=
  match n with
  | 0 => leaf 0
  | S k => if b then arr (comb b k) (leaf 0) else arr (leaf 0) (comb b k)
  end.

Lemma spines n : L (comb true n)=n /\ R (comb false n)=n.
Proof. induction n;[now split|]. split;[exact (f_equal S (proj1 IHn))|exact (f_equal S (proj2 IHn))]. Qed.

Lemma size_comb b n : weight (comb b n)=4*n+3.
Proof. induction n;[reflexivity|]. destruct b;cbn [comb weight];lia. Qed.

Lemma price_comb b n : self (comb b n)=Nat.max 1 (n-62).
Proof.
  induction n as [|n ih];[reflexivity|].
  destruct (le_dec (S n) 63) as [small|big].
  - rewrite compressed by (rewrite size_comb;lia). lia.
  - assert (high : 256<weight (comb b (S n))) by (rewrite size_comb;lia).
    assert (unit : self (leaf 0)=1) by reflexivity.
    destruct b;cbn [comb] in *;rewrite missed by exact high;rewrite unit,ih;lia.
Qed.

Lemma limit a : 6+L a <= repair a + 66.
Proof.
  pose proof (exposed (arr a a)) as low.
  change (L (arr a a)) with (S (L a)) in low. unfold repair. unfold self in low. lia.
Qed.

Lemma witness i j : 7<=i -> 4<=j -> i<=j+66 ->
  let a:=arr (comb true (i-7)) (comb false (j-4)) in 6+L a=i /\ repair a=j.
Proof.
  intros hi hj cap. cbv zeta.
  set (x:=comb true (i-7)). set (y:=comb false (j-4)).
  assert (l : L (arr x y)=S (i-7)) by exact (f_equal S (proj1 (spines (i-7)))).
  assert (r : R (arr x y)=S (j-4)) by exact (f_equal S (proj2 (spines (j-4)))).
  pose proof (step x y) as short. unfold x at 2 in short. unfold y at 2 in short.
  rewrite !price_comb in short.
  pose proof (step (arr x y) (arr x y)) as upper.
  unfold self in short,upper. unfold repair. lia.
Qed.

Theorem spectrum i j :
  (exists a, 6+L a=i /\ repair a=j) <->
  i=6 /\ j=3 \/ 7<=i /\ 4<=j /\ i<=j+66.
Proof.
  split.
  - intros [[n|x y] [<- <-]];[left;now split|]. right.
    pose proof (limit (arr x y)). unfold repair in *.
    change (L (arr x y)) with (S (L x)) in *. change (R (arr x y)) with (S (R y)) in *. lia.
  - intros [[-> ->]|[hi [hj cap]]].
    + exists (leaf 0). now split.
    + eexists. exact (@witness i j hi hj cap).
Qed.

Print Assumptions width.
Print Assumptions exposed.
Print Assumptions step.
Print Assumptions spines.
Print Assumptions size_comb.
Print Assumptions price_comb.
Print Assumptions limit.
Print Assumptions witness.
Print Assumptions spectrum.
