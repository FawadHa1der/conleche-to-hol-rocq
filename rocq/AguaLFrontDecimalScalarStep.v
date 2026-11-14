(** The actual scalar fallback's masked UInt8 subtraction is the digit
    value on ASCII decimal bytes, retaining modular accumulator arithmetic. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
 AguaLFrontInputList AguaLFrontDecimalLanes AguaLFrontReadNatScalar.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
 AguaLFrontInputList AguaLFrontDecimalLanes AguaLFrontReadNatScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalScalarStep.
Local Opaque U W UB B word byte add sub mul evalBin.
Theorem decimal_step_digit m index acc start : U index=Z.of_nat start ->
 48<=UB(nth start(bytes m 243)(B 0))<=57 ->
 U(decimalStep m index acc)=(U acc*10+(UB(nth start(bytes m 243)(B 0))-48))mod wordModulus.
Proof.
 intros Index Digit;unfold decimalStep;rewrite Index,getD_natural.
 assert(Sub:U(sub(W(UB(nth start(bytes m 243)(B 0))))(W 48))=UB(nth start(bytes m 243)(B 0))-48).
 { rewrite sub_unsigned;rewrite !word_constant_value by(unfold wordModulus;lia);apply Z.mod_small;unfold wordModulus;lia. }
 assert(Mask:U(evalBin BAnd(sub(W(UB(nth start(bytes m 243)(B 0))))(W 48))(W 255))=
 UB(nth start(bytes m 243)(B 0))-48).
 { cbn[evalBin];rewrite Sub;change(U(W 255))with 255;rewrite U_W.
   change 255 with(2^8-1);rewrite land_mask by lia;apply Z.mod_small;unfold wordModulus;lia. }
 rewrite add_unsigned,mul_unsigned,Mask;change(U(W 10))with 10.
 rewrite Z.add_mod,(Z.add_mod(U acc*10)),Z.mod_mod by(unfold wordModulus;discriminate);reflexivity.
Qed.
Print Assumptions decimal_step_digit.
End AguaLFrontDecimalScalarStep.
