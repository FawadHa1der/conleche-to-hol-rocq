(** The emitted 256-entry scan table stops exactly at the complement of
    its byte predicate; the physical byte bound discharges every lookup. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode.
Import ListNotations X64Words AguaL AguaLFrontInputList AguaLFrontSkipCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSkipClass.
Local Opaque word byte U W B UB.
Theorem skip_class_byte p b : getD(B 0)(skipClasses p)(UB b)=if p(Z.to_nat(UB b))then B 0 else B 1.
Proof.
 replace(UB b)with(Z.of_nat(Z.to_nat(UB b)))at 1 by(rewrite Z2Nat.id by apply(UB_range _);reflexivity).
 rewrite getD_natural;unfold skipClasses.
 rewrite(@nth_indep byte(map(fun n=>if p n then B 0 else B 1)(seq 0 256))
   (Z.to_nat(UB b))(B 0)(if p 0%nat then B 0 else B 1))by(rewrite length_map,length_seq;pose proof(UB_range b);lia).
 rewrite(@map_nth nat byte(fun n=>if p n then B 0 else B 1)(seq 0 256)0%nat(Z.to_nat(UB b))).
 rewrite seq_nth by(pose proof(UB_range b);lia);reflexivity.
Qed.
Theorem skip_class_zero p b : (UB(getD(B 0)(skipClasses p)(UB b))=?0)=p(Z.to_nat(UB b)).
Proof. rewrite skip_class_byte;destruct(p(Z.to_nat(UB b)));reflexivity. Qed.
End AguaLFrontSkipClass.
