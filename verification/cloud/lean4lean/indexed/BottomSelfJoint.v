(** Exact simultaneous spectrum of the two spines and the public
    retagged inference cost. These determine both orders of raw
    comparison, failed inference and the cost of the repaired
    comparison. The 256-node alpha shortcut cuts off a doubled
    annotation first, then its two copies individually. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

From Joint Require Import BottomSelfPublic BottomSelfRaw BottomRawBound BottomSelfSpectrum.

Definition possible l r n :=
  (l=0 /\ r=0 /\ n=2) \/
  (1<=l /\ 1<=r /\
   (n=2 /\ l+r<=32 \/
    3<=l+r /\ (n=3 /\ l+r<=64 \/ 4<=n /\ l<=n+60 /\ r<=n+60))).

Lemma right_bound a : R a <= self a+62.
Proof.
  induction a as [i|x _ y ih];[change (0<=1+62);lia|].
  destruct (le_dec (weight (arr x y)) 256) as [small|big].
  - pose proof (width (arr x y)). rewrite compressed by exact small. lia.
  - rewrite missed by lia. change (R (arr x y)) with (S (R y)). lia.
Qed.

Lemma doubled a : 256<weight (arr a a) -> bind_fuel a=2+self a.
Proof.
  intro big. change (S (self (arr a a))=2+self a).
  rewrite missed by exact big. now rewrite Nat.max_id.
Qed.

Lemma required a : possible (L a) (R a) (bind_fuel a).
Proof.
  destruct a as [i|x y];[left;repeat split|]. right.
  assert (min_size : 4*(L (arr x y)+R (arr x y)) <= weight (arr x y)+1).
  { pose proof (width x). pose proof (width y).
    change (L (arr x y)) with (S (L x)). change (R (arr x y)) with (S (R y)).
    cbn [weight]. lia. }
  split;[change (1<=S (L x));lia|]. split;[change (1<=S (R y));lia|].
  set (a:=arr x y) in *.
  destruct (le_dec (weight (arr a a)) 256) as [small|big].
  - left. change (S (self (arr a a))=2 /\ L a+R a<=32). rewrite compressed by exact small.
    change (S (weight a+weight a)<=256) in small. lia.
  - right. split.
    + unfold a in *. destruct x,y;try (cbn [weight] in big;lia);
        unfold L,R;cbn [ShapeBase.left_depth ShapeBase.right_depth AtomView.shape];lia.
    + rewrite doubled by lia. destruct (le_dec (weight a) 256) as [small|miss].
      * left. rewrite compressed by exact small. lia.
      * right. pose proof (exposed a). pose proof (right_bound a).
        assert (two : 2<=self a).
        { unfold a in *. rewrite missed by lia.
          pose proof (BottomSelfBill.positive x x). unfold self. lia. }
        lia.
Qed.

Definition graft (b:bool) i j k :=
  if b
  then arr (arr (comb true i) (comb true k)) (comb false j)
  else arr (comb true j) (arr (comb false k) (comb false i)).

Lemma frame b i j k :
  L (graft b i j k)=(if b then 2+i else 1+j) /\
  R (graft b i j k)=(if b then 1+j else 2+i) /\
  weight (graft b i j k)=4*(i+j+k+2)+3.
Proof.
  destruct b;unfold graft;split.
  - exact (f_equal (fun n=>S (S n)) (proj1 (spines i))).
  - split;[exact (f_equal S (proj2 (spines j)))|cbn [weight];rewrite !size_comb;lia].
  - exact (f_equal S (proj1 (spines j))).
  - split;[exact (f_equal (fun n=>S (S n)) (proj2 (spines i)))|cbn [weight];rewrite !size_comb;lia].
Qed.

Lemma large b i j n :
  4<=n -> i<=n+58 -> j<=n+59 -> exists k, bind_fuel (graft b i j k)=n.
Proof.
  intros low il jr.
  destruct (Nat.eq_dec n 4) as [->|strict].
  - exists (62-i). pose proof (proj2 (proj2 (frame b i j (62-i)))) as w.
    rewrite doubled by (change (256<S (weight (graft b i j (62-i))+weight (graft b i j (62-i))));lia).
    destruct b;unfold graft in *;rewrite missed by lia;
      rewrite !compressed by (cbn [weight];rewrite !size_comb;lia);reflexivity.
  - exists (n+58). pose proof (proj2 (proj2 (frame b i j (n+58)))) as w.
    rewrite doubled by (change (256<S (weight (graft b i j (n+58))+weight (graft b i j (n+58))));lia).
    destruct b;unfold graft in *;rewrite missed by lia;
      rewrite missed by (cbn [weight];rewrite !size_comb;lia);
      rewrite !price_comb;lia.
Qed.

Lemma attainable b i j n :
  (n=3 /\ i+j+3<=64 \/ 4<=n /\ i<=n+58 /\ j<=n+59) ->
  exists k, bind_fuel (graft b i j k)=n.
Proof.
  intros [[-> bound]|[a [u v]]];[|now apply large].
  exists (30-(i+j)).
  pose proof (proj2 (proj2 (frame b i j (30-(i+j))))) as w.
  set (a:=graft _ _ _ _) in *.
  rewrite doubled by (change (256<S (weight a+weight a));lia).
  rewrite compressed by lia. reflexivity.
Qed.

Theorem joint l r n :
  (exists a, L a=l /\ R a=r /\ bind_fuel a=n) <-> possible l r n.
Proof.
  split;[intros [a [<- [<- <-]]];apply required|].
  intros [[-> [-> ->]]|[hl [hr [[-> small]|[room size]]]]].
  - exists (leaf 0). repeat split.
  - exists (arr (comb true (l-1)) (comb false (r-1))).
    split;[change (S (L (comb true (l-1)))=l);rewrite (proj1 (spines _));lia|].
    split;[change (S (R (comb false (r-1)))=r);rewrite (proj2 (spines _));lia|].
    set (a:=arr _ _). change (S (self (arr a a))=2).
    rewrite compressed by (unfold a;cbn [weight];rewrite !size_comb;lia). reflexivity.
  - destruct (le_dec 2 l) as [yes|no].
    + destruct (@attainable true (l-2) (r-1) n ltac:(lia)) as [k hit].
      exists (graft true (l-2) (r-1) k).
      destruct (frame true (l-2) (r-1) k) as [p [q _]]. rewrite p,q,hit. lia.
    + destruct (@attainable false (r-2) (l-1) n ltac:(lia)) as [k hit].
      exists (graft false (r-2) (l-1) k).
      destruct (frame false (r-2) (l-1) k) as [p [q _]]. rewrite p,q,hit. lia.
Qed.

Print Assumptions right_bound.
Print Assumptions doubled.
Print Assumptions required.
Print Assumptions frame.
Print Assumptions large.
Print Assumptions attainable.
Print Assumptions joint.
