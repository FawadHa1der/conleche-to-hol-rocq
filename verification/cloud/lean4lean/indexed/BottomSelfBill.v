(** Different left depths force a first disagreement, no matter
    how expensive the unvisited right subtrees might be. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomSelf BottomCompare.

Lemma depth_equal a b : same a b=true -> L a=L b.
Proof.
  rewrite agrees. revert b. induction a as [i|x ih y _];intros [j|u v] eq;try discriminate.
  - reflexivity.
  - injection eq as left right. exact (f_equal S (ih u left)).
Qed.

Lemma separate a b : L a<>L b ->
  same a b=false /\ core_alpha_eq (paint a) (paint b)=false.
Proof.
  intro ne. assert (s : same a b=false).
  { destruct (same a b) eqn:e;[exfalso;apply ne;now apply depth_equal|reflexivity]. }
  split;[exact s|]. destruct (core_alpha_eq _ _) eqn:e;[|reflexivity].
  apply check_alpha in e. congruence.
Qed.

Fixpoint under n a :=
  match n,a with
  | S k,arr x _ => under k x
  | _,_ => a
  end.

Theorem unequal a b : L a < L b ->
  bill a b = 5+L a /\ bill b a = 4+L a+R (under (S (L a)) b).
Proof.
  revert b. induction a as [i|x ih y _];intros [j|u v] lt;try (change (L (leaf j)) with 0 in lt;lia).
  - split;reflexivity.
  - destruct (@separate (arr x y) (arr u v) ltac:(lia)) as [_ l].
    destruct (@separate (arr u v) (arr x y) ltac:(lia)) as [_ r].
    change (S (L x)<S (L u)) in lt.
    destruct (@separate x u ltac:(lia)) as [lu _].
    destruct (@separate u x ltac:(lia)) as [ul _].
    destruct (ih u ltac:(lia)) as [p q].
    cbn [bill]. rewrite l,r,lu,ul,p,q. split;reflexivity.
Qed.

Lemma end_leaf a : R (under (L a) a)=0.
Proof. induction a as [i|x ih y _];[reflexivity|exact ih]. Qed.

Theorem double a :
  same a (arr a a)=false /\ same (arr a a) a=false /\
  bill a (arr a a)=5+L a /\ bill (arr a a) a=4+L a.
Proof.
  assert (lt : L a<L (arr a a)) by exact (Nat.lt_succ_diag_r _).
  destruct (@unequal a (arr a a) lt) as [p q].
  split;[apply separate;lia|]. split;[apply separate;lia|]. split;[exact p|].
  rewrite q. cbn [under]. now rewrite end_leaf,Nat.add_0_r.
Qed.

Lemma positive a b : 0<bill a b.
Proof.
  destruct a,b;cbn [bill];try lia. destruct (core_alpha_eq _ _);lia.
Qed.

Print Assumptions depth_equal.
Print Assumptions separate.
Print Assumptions unequal.
Print Assumptions double.
Print Assumptions positive.
