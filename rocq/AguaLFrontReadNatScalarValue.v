(** All finite scalar decimal executions compute the physical digit
    interval, with non-overflow derived from the final decimal bound. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontReadNatScalar
 AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontDecimalScalarStep.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontReadNatScalar
 AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontDecimalScalarStep.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatScalarValue.
Local Opaque U W UB B word byte add decimalStep decimalValue.
Theorem read_scalar_value fuel m index ending acc value :
 readScalar fuel m index ending acc=Some value ->
 forall start count,U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 U acc*10^Z.of_nat count+decimalValue(bytes m 243)start count<wordModulus ->
 U value=U acc*10^Z.of_nat count+decimalValue(bytes m 243)start count.
Proof.
 revert index acc value;induction fuel as[|fuel IH];intros index acc value Run start count Index Ending Digits Bound;[discriminate|].
 cbn[readScalar]in Run;destruct count as[|count].
 - assert(Done:(U ending<=?U index)=true)by(apply Z.leb_le;rewrite Index,Ending,Nat.add_0_r;lia).
   rewrite Done in Run;injection Run as Value;subst value;cbn[decimalValue];change(10^Z.of_nat 0)with 1;ring.
 - assert(More:(U ending<=?U index)=false)by(apply Z.leb_gt;rewrite Index,Ending;lia).
   rewrite More in Run.
   assert(NextIndex:U(add index(W 1))=Z.of_nat(Datatypes.S start)).
   { rewrite add_unsigned;change(U(W 1))with 1;rewrite Z.mod_small;[rewrite Index;lia|pose proof(U_range ending);rewrite Index;lia]. }
   assert(TailDigits:forall j,(Datatypes.S start<=j<Datatypes.S start+count)%nat ->
    48<=UB(nth j(bytes m 243)(B 0))<=57)by(intros;apply Digits;lia).
   pose proof(decimal_value_bound(bytes m 243)(Datatypes.S start)count TailDigits)as[TailLow TailHigh].
   assert(Power:1<=10^Z.of_nat count)by(pose proof(Z.pow_pos_nonneg 10(Z.of_nat count)ltac:(lia)ltac:(lia));lia).
   assert(Digit:48<=UB(nth start(bytes m 243)(B 0))<=57)by(apply Digits;lia).
   assert(NextBound:0<=U acc*10+(UB(nth start(bytes m 243)(B 0))-48)<wordModulus).
   { cbn[decimalValue]in Bound;rewrite Nat2Z.inj_succ,Z.pow_succ_r in Bound by lia;pose proof(U_range acc);nia. }
   assert(NextAcc:U(decimalStep m index acc)=U acc*10+(UB(nth start(bytes m 243)(B 0))-48)).
   { rewrite(decimal_step_digit m index acc start Index Digit),Z.mod_small by exact NextBound;reflexivity. }
   assert(Combined:U(decimalStep m index acc)*10^Z.of_nat count+decimalValue(bytes m 243)(Datatypes.S start)count=
     U acc*10^Z.of_nat(Datatypes.S count)+decimalValue(bytes m 243)start(Datatypes.S count)).
   { rewrite NextAcc;cbn[decimalValue];rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia;ring. }
   rewrite <-Combined;apply(IH _ _ value Run(Datatypes.S start)count);try assumption.
   + rewrite Ending;f_equal;lia.
   + rewrite Combined;exact Bound.
Qed.
Theorem read_scalar_zero fuel m index ending value start count :
 readScalar fuel m index ending(W 0)=Some value ->
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) -> (count<=18)%nat ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 U value=decimalValue(bytes m 243)start count.
Proof.
 intros Run Index Ending Short Digits;pose proof(decimal_value_short(bytes m 243)start count Short Digits)as Range.
 pose proof(read_scalar_value fuel m index ending(W 0)value Run start count Index Ending Digits)as Value.
 change(U(W 0))with 0 in Value;rewrite Z.mul_0_l,Z.add_0_l in Value;apply Value;lia.
Qed.
Print Assumptions read_scalar_zero.
End AguaLFrontReadNatScalarValue.
