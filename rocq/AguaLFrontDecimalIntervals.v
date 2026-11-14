(** Composition and bounds of physical decimal byte intervals. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaLFrontDecimalReadValue.
Import ListNotations X64Words AguaLFrontDecimalReadValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalIntervals.
Local Opaque UB B byte.
Theorem decimal_value_add xs m n start :
 decimalValue xs start(m+n)=decimalValue xs start m*10^(Z.of_nat n)+decimalValue xs(start+m)n.
Proof.
 revert start;induction m as[|m IH];intro start.
 - cbn[decimalValue Nat.add];rewrite Nat.add_0_r;ring.
 - cbn[decimalValue Nat.add];rewrite IH,Nat2Z.inj_add,Z.pow_add_r by lia.
   replace(Datatypes.S start+m)%nat with(start+Datatypes.S m)%nat by lia;ring.
Qed.
Theorem decimal_value_bound xs start count :
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j xs(B 0))<=57) ->
 0<=decimalValue xs start count<10^(Z.of_nat count).
Proof.
 revert start;induction count as[|count IH];intros start Digits.
 - cbn[decimalValue];change(0<=0<1);lia.
 - cbn[decimalValue];destruct(IH(Datatypes.S start))as[Low High].
   { intros j Inside;apply Digits;lia. }
   specialize(Digits start ltac:(lia)).
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
   assert(Power:0<10^Z.of_nat count)by(apply Z.pow_pos_nonneg;lia);nia.
Qed.
Theorem decimal_value_short xs start count : (count<=18)%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j xs(B 0))<=57) ->
 0<=decimalValue xs start count<wordModulus.
Proof.
 intros Short Digits;pose proof(decimal_value_bound xs start count Digits)as Bounds.
 assert(Monotone:10^Z.of_nat count<=10^18)by(apply Z.pow_le_mono_r;lia).
 assert(Size:10^18<wordModulus)by(vm_compute;reflexivity);lia.
Qed.
Print Assumptions decimal_value_short.
End AguaLFrontDecimalIntervals.
