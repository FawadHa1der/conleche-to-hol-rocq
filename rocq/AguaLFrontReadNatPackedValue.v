(** Meaning of the actual packed branch values at the source start/end
    coordinates; loaded prefix padding is discharged arithmetically. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDecimalWord
 AguaLFrontDecimalMask AguaLFrontDecimalReadValue AguaLFrontDecimalTwoWords AguaLFrontReadNatPacked.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDecimalWord
 AguaLFrontDecimalMask AguaLFrontDecimalReadValue AguaLFrontDecimalTwoWords AguaLFrontReadNatPacked.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontReadNatPackedValue.
Local Opaque U W UB B word byte sub swar8Word evalBin le64.
Lemma ending_back ending back : 0<=back<=U ending ->
 U(sub ending(W back))=U ending-back.
Proof.
 intro Bounds;rewrite sub_unsigned;rewrite U_W,(Z.mod_small back wordModulus)by(pose proof(U_range ending);lia).
 apply Z.mod_small;pose proof(U_range ending);lia.
Qed.
Theorem read_one_value_digits m ending width start count :
 (1<=count<=8)%nat -> 8<=U ending -> U ending=Z.of_nat(start+count) ->
 width=W(Z.of_nat(count-1)) ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 U(readOneValue m ending width)=decimalValue(bytes m 243)start count.
Proof.
 intros Count Ending End Width Digits;subst width.
 unfold readOneValue;change(readMask 7(W(Z.of_nat(count-1))))with(partialMask count).
 rewrite ending_back by lia.
 set(base:=Z.to_nat(U ending-8)).
 assert(Base:Z.of_nat base=U ending-8)by(unfold base;rewrite Z2Nat.id by lia;reflexivity).
 rewrite <-Base;rewrite(read_word_digits(bytes m 243)base count Count).
 - f_equal;lia.
 - intros k Range;apply Digits;lia.
Qed.
Theorem read_two_value_digits m ending width start count :
 (9<=count<=16)%nat -> 16<=U ending -> U ending=Z.of_nat(start+count) ->
 width=W(Z.of_nat(count-1)) ->
 (forall j,(start<=j<start+count)%nat -> 48<=UB(nth j(bytes m 243)(B 0))<=57) ->
 U(readTwoValue m ending width)=decimalValue(bytes m 243)start count.
Proof.
 intros Count Ending End Width Digits;subst width;unfold readTwoValue.
 change(readMask 15(W(Z.of_nat(count-1))))with(partialMaskTwo count).
 rewrite !ending_back by lia.
 set(base:=Z.to_nat(U ending-16)).
 assert(Base:Z.of_nat base=U ending-16)by(unfold base;rewrite Z2Nat.id by lia;reflexivity).
 replace(U ending-16)with(Z.of_nat base)by lia.
 replace(U ending-8)with(Z.of_nat(base+8))by lia.
 change(U(readTwoWords(bytes m 243)base count)=decimalValue(bytes m 243)start count).
 rewrite read_two_words_digits by(first[exact Count|intros j Inside;apply Digits;lia]);f_equal;lia.
Qed.
Print Assumptions read_one_value_digits.
Print Assumptions read_two_value_digits.
End AguaLFrontReadNatPackedValue.
