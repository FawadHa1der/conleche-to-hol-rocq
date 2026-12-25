(** Interpret depth at the order of the annotated operator. A ground
    element describes an input. At the next order a function transforms
    such elements, and higher orders act on those functions. No evaluation
    of raw replacements is needed to compute this measure. *)
From Stdlib Require Import List Arith Lia.
From Joint Require Import Arrows.
From Grove Require Import Forest.
Set Implicit Arguments.
Local Unset Lia Cache.

Section Algebra.
Variable T:Type.
Variable bump:T->T.
Variable scale:nat->T->T.

Fixpoint space (n:nat): Type :=
  match n with
  | 0=>T
  | S k=>space k -> space k
  end.

Fixpoint tick n : space n -> space n :=
  match n return space n -> space n with
  | 0=>bump
  | S k=>fun (d:space (S k)) (x:space k)=>tick k (d x)
  end.

Fixpoint repeat_fn {T:Type} (i:nat) (f:T->T) (x:T) : T :=
  match i with 0=>x | S j=>f (repeat_fn j f x) end.

Definition church n r:space (S n):=
  match n return space (S n) with
  | 0=>scale r
  | S k=>fun (d:space (S k)) (x:space k)=>tick k (repeat_fn r d x)
  end.

Fixpoint meaning (n:nat) (q:block):space (S n) :=
  match q with
  | num r=>church n r
  | join l r=>meaning (S n) l (meaning n r)
  end.
Fixpoint height (seed:T) (x:input):T :=
  match x with
  | base=>seed
  | push q y=>meaning 0 q (height seed y)
  end.

Lemma left_pair n i j :
  meaning n (join (num i) (num j))=tick (S n) (repeat_fn i (church n j)).
Proof. reflexivity. Qed.
End Algebra.

Definition effect n m w:=match n with 0=>m*w | S _=>w^m end.

Lemma once n w : effect n 1 w=w.
Proof. destruct n;unfold effect;[apply Nat.mul_1_l|apply Nat.pow_1_r]. Qed.

Lemma twice n m d w : effect n (m*d) w=effect n m (effect n d w).
Proof.
  destruct n;cbn [effect];[symmetry;apply Nat.mul_assoc|].
  rewrite (Nat.mul_comm m d),Nat.pow_mul_r. reflexivity.
Qed.

Print Assumptions left_pair.
Print Assumptions once.
Print Assumptions twice.
