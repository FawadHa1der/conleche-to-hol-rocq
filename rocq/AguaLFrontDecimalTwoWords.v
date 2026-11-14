(** Exact nine-through-sixteen digit packed path: the first partial word
    is scaled by 10^8 and the final full word supplies the low digits. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
  AguaLFrontDecimalWord AguaLFrontDecimalMask AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaHandleBitOps
  AguaLFrontDecimalWord AguaLFrontDecimalMask AguaLFrontDecimalReadValue AguaLFrontDecimalIntervals.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalTwoWords.
Definition partialMaskTwo n:=evalBin BShl(W 1085102592571150095)
 (evalBin BShl(sub(W 15)(W(Z.of_nat(n-1))))(W 3)).
Lemma partial_mask_two n : (9<=n<=16)%nat -> partialMaskTwo n=partialMask(n-8).
Proof.
 intro N;do 9(destruct n as[|n];[lia|]).
 do 7(destruct n as[|n];[vm_compute;reflexivity|]).
 assert(n=0)%nat by lia;subst;vm_compute;reflexivity.
Qed.
Definition readTwoWords xs base n:=
 add(mul(swar8Word(evalBin BAnd(le64 xs(Z.of_nat base))(partialMaskTwo n)))(W 100000000))
 (swar8Word(evalBin BAnd(le64 xs(Z.of_nat(base+8)))(W 1085102592571150095))).
Local Opaque U W UB B word byte add mul swar8Word.
Theorem read_two_words_digits xs base n : (9<=n<=16)%nat ->
 (forall j,(base+(16-n)<=j<base+16)%nat -> 48<=UB(nth j xs(B 0))<=57) ->
 U(readTwoWords xs base n)=decimalValue xs(base+(16-n))n.
Proof.
 intros N Digits;unfold readTwoWords;rewrite partial_mask_two by exact N.
 change(W 1085102592571150095)with(partialMask 8).
 pose proof(read_word_digits xs base(n-8)ltac:(lia))as First.
 assert(F:U(swar8Word(evalBin BAnd(le64 xs(Z.of_nat base))(partialMask(n-8))))=
  decimalValue xs(base+(16-n))(n-8)).
 { rewrite First.
   - f_equal;lia.
   - intros k Range;apply Digits;lia. }
 pose proof(read_word_digits xs(base+8)8 ltac:(lia))as Last.
 assert(L:U(swar8Word(evalBin BAnd(le64 xs(Z.of_nat(base+8)))(partialMask 8)))=
  decimalValue xs(base+8)8).
 { rewrite Last.
   - f_equal;lia.
   - intros k Range;apply Digits;lia. }
 assert(Joined:decimalValue xs(base+(16-n))n=
   decimalValue xs(base+(16-n))(n-8)*100000000+decimalValue xs(base+8)8).
 { pose proof(decimal_value_add xs(n-8)8(base+(16-n)))as Join.
   replace(n-8+8)%nat with n in Join by lia.
   replace(base+(16-n)+(n-8))%nat with(base+8)%nat in Join by lia.
   change(10^Z.of_nat 8)with 100000000 in Join;exact Join. }
 assert(Whole:0<=decimalValue xs(base+(16-n))n<wordModulus).
 { apply decimal_value_short;[lia|intros j Inside;apply Digits;lia]. }
 assert(Nonnegative:0<=decimalValue xs(base+8)8).
 { destruct(decimal_value_bound xs(base+8)8)as[Low High];[intros j Inside;apply Digits;lia|exact Low]. }
 rewrite add_unsigned,mul_unsigned,F,L,word_constant_value by(unfold wordModulus;lia).
 rewrite(Z.mod_small(decimalValue xs(base+(16-n))(n-8)*100000000)).
 - rewrite <-Joined,Z.mod_small by exact Whole;reflexivity.
 - pose proof(U_range(swar8Word(evalBin BAnd(le64 xs(Z.of_nat base))(partialMask(n-8)))));rewrite F in H;lia.
Qed.
Print Assumptions read_two_words_digits.
End AguaLFrontDecimalTwoWords.
