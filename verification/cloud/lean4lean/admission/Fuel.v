(** An exact fuel boundary for the two-constructor fixture. This
    calculation uses a symbolic predecessor, so the positive case covers
    every larger fuel without any general fuel monotonicity assumption. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Declarations InductiveUtils Inductive.
From Joint Require Import Fixture.
Import ListNotations.

Definition minimum := 1.

Theorem derive_all n :
  derive_inductive n [] [] 0 [specB] =
  if Nat.leb minimum n then Accept [recAt LZero; ctorL; ctorR; indB]
  else Decline OutOfFuel.
Proof. destruct n; reflexivity. Qed.

Theorem admit_all n :
  admit_inductive n [] [indB] [ctorL;ctorR] [recAt LZero] =
  if Nat.leb minimum n then Accept [recAt LZero; ctorL; ctorR; indB]
  else Decline OutOfFuel.
Proof. destruct n; reflexivity. Qed.

Print Assumptions derive_all.
Print Assumptions admit_all.
