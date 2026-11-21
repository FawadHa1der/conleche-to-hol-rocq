(** Original 19-digit chunks compute the exact mathematical decimal value
    and its exact power of ten; leading zeroes are allowed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkInvoke
 AguaLFrontDecChunkScalar AguaLFrontDecChunkPower AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontReadNatScalarValue.
Import ListNotations X64Words AguaL AguaLFrontNatLiteralArithmeticCode AguaLFrontDecChunkInvoke
 AguaLFrontDecChunkScalar AguaLFrontDecChunkPower AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontReadNatScalarValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecChunkValue.
Local Opaque U W add.
Theorem dec_chunk_value p name fuel s start length first count returned final:
 lookup p name=Some exactDecChunk->U start=Z.of_nat first->U length=Z.of_nat count->
 Z.of_nat(first+count)<wordModulus->(count<=19)%nat->
 (forall j,(first<=j<first+count)%nat->48<=UB(nth j(bytes(heap s)243)(B 0))<=57)->
 invoke p(exec p fuel)name[start;length]s=Ok(returned,final)->
 final=s /\exists value power,returned=[value;power] /\
 U value=decimalValue(bytes(heap s)243)first count /\U power=10^Z.of_nat count.
Proof.
 intros Lookup Start Length Fits Short Digits Run.
 destruct(dec_chunk_invoke p name fuel s start length returned final Lookup Run)as[Final[value[power[Values Model]]]].
 pose proof(decimal_chunk_power_bound count Short)as PowerBound.
 pose proof(decimal_value_bound(bytes(heap s)243)first count Digits)as ValueBound.
 assert(Interval:U start+U length<wordModulus)by(rewrite Start,Length;rewrite Nat2Z.inj_add in Fits;exact Fits).
 assert(Position:U(W 0)<=U length)by(change(U(W 0))with 0;pose proof(U_range length);lia).
 pose proof(dec_chunk_scalar fuel(heap s)start length(W 0)(W 0)(W 1)value power Interval Position Model)as Scalar.
 assert(Index:U(add start(W 0))=Z.of_nat first).
 { rewrite add_unsigned;change(U(W 0))with 0;rewrite Z.add_0_r,Z.mod_small by(apply U_range);exact Start. }
 assert(Ending:U(add start length)=Z.of_nat(first+count)).
 { rewrite add_unsigned,Z.mod_small by(pose proof(U_range start);pose proof(U_range length);lia);rewrite Start,Length,Nat2Z.inj_add;reflexivity. }
 pose proof(read_scalar_value fuel(heap s)(add start(W 0))(add start length)(W 0)value Scalar first count Index Ending Digits)as Val.
 change(U(W 0))with 0 in Val;rewrite Z.mul_0_l,Z.add_0_l in Val.
 assert(PowerFit:U(W 1)*10^Z.of_nat count<wordModulus)by(change(U(W 1))with 1;lia).
 pose proof(dec_chunk_power fuel(heap s)start length(W 0)(W 0)(W 1)value power Model 0 count eq_refl Length PowerFit)as Pow.
 change(U(W 1))with 1 in Pow;rewrite Z.mul_1_l in Pow.
 split;[exact Final|exists value,power;split;[exact Values|split;[apply Val;lia|exact Pow]]].
Qed.
End AguaLFrontDecChunkValue.
Print Assumptions AguaLFrontDecChunkValue.dec_chunk_value.
