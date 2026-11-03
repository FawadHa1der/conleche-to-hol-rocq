(** Structural Nat recurrence equations determine every ground result.
    The installer must supply these laws from its pre-insertion certificates;
    this module performs the arithmetic inductions, without extra set axioms. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import Syntax CoreNative.
Unset Implicit Arguments.
Module NatRecurrenceValues.
Import CoreNative.
Section Arithmetic.
Context {V : Type}.
Variable (applyV : V -> V -> V) (value : Name -> V) (number : nat -> V).
Definition op1 c x := applyV (value c) x.
Definition op2 c x y := applyV (op1 c x) y.
Hypothesis successor : forall n, number (S n)=op1 natSuccName (number n).
Variable enabled : Name -> Prop.
Record Laws : Prop := {
  pred_zero : enabled natPredName -> op1 natPredName (number 0)=number 0;
  pred_succ : enabled natPredName -> forall n, op1 natPredName (number (S n))=number n;
  add_zero : enabled natAddName -> forall n, op2 natAddName (number n) (number 0)=number n;
  add_succ : enabled natAddName -> forall n k, op2 natAddName (number n) (number (S k))=
    op1 natSuccName (op2 natAddName (number n) (number k));
  sub_zero : enabled natSubName -> forall n, op2 natSubName (number n) (number 0)=number n;
  sub_succ : enabled natSubName -> forall n k, op2 natSubName (number n) (number (S k))=
    op1 natPredName (op2 natSubName (number n) (number k));
  mul_zero : enabled natMulName -> forall n, op2 natMulName (number n) (number 0)=number 0;
  mul_succ : enabled natMulName -> forall n k, op2 natMulName (number n) (number (S k))=
    op2 natAddName (op2 natMulName (number n) (number k)) (number n);
  pow_zero : enabled natPowName -> forall n, op2 natPowName (number n) (number 0)=number 1;
  pow_succ : enabled natPowName -> forall n k, op2 natPowName (number n) (number (S k))=
    op2 natMulName (op2 natPowName (number n) (number k)) (number n);
  beq_zero_zero : enabled natBeqName -> op2 natBeqName (number 0) (number 0)=value boolTrueName;
  beq_zero_succ : enabled natBeqName -> forall k, op2 natBeqName (number 0) (number (S k))=value boolFalseName;
  beq_succ_zero : enabled natBeqName -> forall n, op2 natBeqName (number (S n)) (number 0)=value boolFalseName;
  beq_succ_succ : enabled natBeqName -> forall n k, op2 natBeqName (number (S n)) (number (S k))=op2 natBeqName (number n) (number k);
  ble_zero : enabled natBleName -> forall k, op2 natBleName (number 0) (number k)=value boolTrueName;
  ble_succ_zero : enabled natBleName -> forall n, op2 natBleName (number (S n)) (number 0)=value boolFalseName;
  ble_succ_succ : enabled natBleName -> forall n k, op2 natBleName (number (S n)) (number (S k))=op2 natBleName (number n) (number k)
}.
Variable laws : Laws.
Theorem pred : enabled natPredName -> forall n, op1 natPredName (number n)=number (Nat.pred n).
Proof. intros hp [|n]; [exact (pred_zero laws hp)|exact (pred_succ laws hp n)]. Qed.
Theorem add : enabled natAddName -> forall a b, op2 natAddName (number a) (number b)=number (a+b).
Proof.
  intros hop a b; induction b as [|b ih].
  - rewrite Nat.add_0_r; exact (add_zero laws hop a).
  - rewrite (add_succ laws hop),ih,<-successor,Nat.add_succ_r; reflexivity.
Qed.
Theorem sub : enabled natSubName -> enabled natPredName -> forall a b, op2 natSubName (number a) (number b)=number (a-b).
Proof.
  intros hop hp a b; induction b as [|b ih].
  - rewrite Nat.sub_0_r; exact (sub_zero laws hop a).
  - rewrite (sub_succ laws hop),ih,(pred hp),Nat.sub_succ_r; reflexivity.
Qed.
Theorem mul : enabled natMulName -> enabled natAddName -> forall a b, op2 natMulName (number a) (number b)=number (a*b).
Proof.
  intros hop ha a b; induction b as [|b ih].
  - rewrite Nat.mul_0_r; exact (mul_zero laws hop a).
  - rewrite (mul_succ laws hop),ih,(add ha),Nat.mul_succ_r; reflexivity.
Qed.
Theorem pow : enabled natPowName -> enabled natMulName -> enabled natAddName -> forall a b, op2 natPowName (number a) (number b)=number (Nat.pow a b).
Proof.
  intros hop hm ha a b; induction b as [|b ih].
  - exact (pow_zero laws hop a).
  - rewrite (pow_succ laws hop),ih,(mul hm ha); cbn [Nat.pow]; rewrite Nat.mul_comm; reflexivity.
Qed.
Theorem beq : enabled natBeqName -> forall a b, op2 natBeqName (number a) (number b)=value (if Nat.eqb a b then boolTrueName else boolFalseName).
Proof.
  intro hop; induction a as [|a ih]; intros [|b].
  - exact (beq_zero_zero laws hop).
  - exact (beq_zero_succ laws hop b).
  - exact (beq_succ_zero laws hop a).
  - rewrite (beq_succ_succ laws hop); exact (ih b).
Qed.
Theorem ble : enabled natBleName -> forall a b, op2 natBleName (number a) (number b)=value (if Nat.leb a b then boolTrueName else boolFalseName).
Proof.
  intro hop; induction a as [|a ih]; intros [|b].
  - exact (ble_zero laws hop 0).
  - exact (ble_zero laws hop (S b)).
  - exact (ble_succ_zero laws hop a).
  - rewrite (ble_succ_succ laws hop); exact (ih b).
Qed.
End Arithmetic.
End NatRecurrenceValues.
Print Assumptions NatRecurrenceValues.pow.
Print Assumptions NatRecurrenceValues.ble.
