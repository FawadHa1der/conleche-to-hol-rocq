(** The literal 256-entry scan table recognizes precisely backslash. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontEscapeLoopCode.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontEscapeLoopCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontEscapeClass.
Local Opaque word byte U W B UB.
Theorem escape_class_byte b : getD(B 0)escapeClasses(UB b)=
  if Nat.eqb(Z.to_nat(UB b))92 then B 1 else B 0.
Proof.
  replace(UB b)with(Z.of_nat(Z.to_nat(UB b)))at 1 by (rewrite Z2Nat.id by apply(UB_range _);reflexivity).
  rewrite getD_natural;unfold escapeClasses.
  change(nth(Z.to_nat(UB b))(map(fun i=>if Nat.eqb i 92 then B 1 else B 0)(seq 0 256))
    ((fun i=>if Nat.eqb i 92 then B 1 else B 0)0%nat)=
      if Nat.eqb(Z.to_nat(UB b))92 then B 1 else B 0).
  rewrite map_nth,seq_nth by (pose proof(UB_range b);lia);reflexivity.
Qed.
Theorem escape_class_zero b :
  Z.eqb(UB(getD(B 0)escapeClasses(UB b)))0=negb(Z.eqb(UB b)92).
Proof.
  rewrite escape_class_byte.
  destruct(Nat.eqb(Z.to_nat(UB b))92)eqn:N;destruct(Z.eqb(UB b)92)eqn:Z;try reflexivity;
    apply Nat.eqb_eq in N || apply Nat.eqb_neq in N;
    apply Z.eqb_eq in Z || apply Z.eqb_neq in Z;pose proof(UB_range b);lia.
Qed.
Print Assumptions escape_class_zero.
End AguaLFrontEscapeClass.
