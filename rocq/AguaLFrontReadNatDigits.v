(** Whole actual read_nat numeric meaning, including its exact wrapping
    18-digit rejection test and every packed/scalar dispatch branch. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps
 AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontReadNatPacked
 AguaLFrontReadNatScalar AguaLFrontReadNatScalarValue AguaLFrontReadNatPackedValue AguaLFrontReadNatExecution.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps
 AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals AguaLFrontReadNatPacked
 AguaLFrontReadNatScalar AguaLFrontReadNatScalarValue AguaLFrontReadNatPackedValue AguaLFrontReadNatExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatDigits.
Local Opaque U W UB B word byte add sub readScalar.
Lemma width_unsigned index ending count : U ending=U index+Z.of_nat count ->
 U(sub ending index)=Z.of_nat count.
Proof.
 intro End;rewrite sub_unsigned;replace(U ending-U index)with(Z.of_nat count)by lia.
 apply Z.mod_small;pose proof(U_range ending);pose proof(U_range index);lia.
Qed.
Theorem read_nat_model_digits fuel m index ending value start count :
 U index=Z.of_nat start -> U ending=Z.of_nat(start+count) ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 readNatModel fuel m index ending=Some value ->
 value=if U(add index(W 18))<?U ending then W 18446744073709551615
 else W(decimalValue(bytes m 243)start count).
Proof.
 intros Index Ending Digits Run;unfold readNatModel in Run.
 destruct(U(add index(W 18))<?U ending)eqn:Long.
 - injection Run as Value;exact(eq_sym Value).
 - assert(Short:(count<=18)%nat).
   { apply Z.ltb_ge in Long;rewrite add_unsigned in Long;change(U(W 18))with 18 in Long.
     pose proof(Z.mod_le(U index+18)wordModulus ltac:(pose proof(U_range index);lia)ltac:(unfold wordModulus;lia));lia. }
   assert(Range:0<=decimalValue(bytes m 243)start count<wordModulus)by(apply decimal_value_short;assumption).
   assert(Scalar:readScalar fuel m index ending(W 0)=Some value -> value=W(decimalValue(bytes m 243)start count)).
   { intro Model;apply U_injective;rewrite word_constant_value by exact Range;apply(read_scalar_zero fuel m index ending value start count);assumption. }
   set(width:=sub(sub ending index)(W 1))in *.
   assert(Difference:U(sub ending index)=Z.of_nat count)by(apply width_unsigned;lia).
   destruct count as[|count].
   + assert(Empty:U width=18446744073709551615).
     { unfold width;rewrite sub_unsigned,Difference;change(U(W 1))with 1;vm_compute;reflexivity. }
     rewrite Empty in Run;change(U(W 8))with 8 in Run;change(U(W 16))with 16 in Run.
     change(18446744073709551615<?8)with false in Run;change(18446744073709551615<?16)with false in Run.
     destruct((8<=?U ending)&&(U ending<=?U(len8 m 243)));cbn[andb]in Run;apply Scalar;exact Run.
   + assert(Width:U width=Z.of_nat count).
     { unfold width;rewrite sub_unsigned,Difference;change(U(W 1))with 1.
       replace(Z.of_nat(Datatypes.S count)-1)with(Z.of_nat count)by lia.
       apply Z.mod_small;pose proof(U_range ending);lia. }
     assert(WidthWord:width=W(Z.of_nat(Datatypes.S count-1))).
     { apply U_injective;rewrite Width,word_constant_value;[f_equal;lia|pose proof(U_range ending);lia]. }
     destruct((U(W 8)<=?U ending)&&(U ending<=?U(len8 m 243)))eqn:Packed.
     * apply andb_true_iff in Packed as[Eight Inside];apply Z.leb_le in Eight;change(U(W 8))with 8 in Eight.
       destruct(U width<?U(W 8))eqn:One.
       -- apply Z.ltb_lt in One;change(U(W 8))with 8 in One;rewrite Width in One.
          injection Run as Value;subst value;apply U_injective;rewrite word_constant_value by exact Range.
          apply(read_one_value_digits m ending width start(Datatypes.S count));try assumption;lia.
       -- apply Z.ltb_ge in One;change(U(W 8))with 8 in One;rewrite Width in One.
          destruct((U width<?U(W 16))&&(U(W 16)<=?U ending))eqn:Two.
          ++ apply andb_true_iff in Two as[Small Sixteen];apply Z.ltb_lt in Small;apply Z.leb_le in Sixteen.
             change(U(W 16))with 16 in Small,Sixteen;rewrite Width in Small.
             injection Run as Value;subst value;apply U_injective;rewrite word_constant_value by exact Range.
             apply(read_two_value_digits m ending width start(Datatypes.S count));try assumption;lia.
          ++ apply Scalar;exact Run.
     * apply Scalar;exact Run.
Qed.
Print Assumptions read_nat_model_digits.
End AguaLFrontReadNatDigits.
