(** The actual one-word short decimal path reads exactly the requested
    trailing digit interval, independent of the preceding loaded bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontDecimalLoad
  AguaLFrontDecimalSwar AguaLFrontDecimalWord AguaLFrontDecimalMask.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontDecimalLoad
  AguaLFrontDecimalSwar AguaLFrontDecimalWord AguaLFrontDecimalMask.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalReadValue.
Fixpoint decimalValue (xs:list byte) (start count:nat):Z:=match count with
 |O=>0|Datatypes.S n=>(UB(nth start xs(B 0))-48)*10^(Z.of_nat n)+decimalValue xs(Datatypes.S start)n end.
Local Opaque U W UB B word byte nth.
Lemma masked_decimal_value xs base n : (1<=n<=8)%nat ->
 maskedDigit n 0(nth base xs(B 0))*10000000+maskedDigit n 1(nth(base+1)xs(B 0))*1000000+
 maskedDigit n 2(nth(base+2)xs(B 0))*100000+maskedDigit n 3(nth(base+3)xs(B 0))*10000+
 maskedDigit n 4(nth(base+4)xs(B 0))*1000+maskedDigit n 5(nth(base+5)xs(B 0))*100+
 maskedDigit n 6(nth(base+6)xs(B 0))*10+maskedDigit n 7(nth(base+7)xs(B 0))=
 decimalValue xs(base+(8-n))n.
Proof.
 intro N;assert(Cases:n=1%nat\/n=2%nat\/n=3%nat\/n=4%nat\/n=5%nat\/n=6%nat\/n=7%nat\/n=8%nat)by lia.
 destruct Cases as [E | [E | [E | [E | [E | [E | [E | E]]]]]]]; subst n;
 cbn[maskedDigit decimalValue Nat.sub Nat.leb];
 repeat match goal with|-context[Datatypes.S(?x+?k)]=>replace(Datatypes.S(x+k))with(x+Datatypes.S k)%nat by lia end;
 repeat match goal with|-context[10^Z.of_nat ?k]=>let v:=eval vm_compute in(10^Z.of_nat k)in change(10^Z.of_nat k)with v end;
 rewrite ?Nat.add_0_r;ring.
Qed.
Theorem read_word_digits xs base n : (1<=n<=8)%nat ->
 (forall k,(8-n<=k<8)%nat -> 48<=UB(nth(base+k)xs(B 0))<=57) ->
 U(swar8Word(evalBin BAnd(le64 xs(Z.of_nat base))(partialMask n)))=decimalValue xs(base+(8-n))n.
Proof.
 intros N Digits.
 rewrite(masked_word_decimal(le64 xs(Z.of_nat base))n
  (nth base xs(B 0))(nth(base+1)xs(B 0))(nth(base+2)xs(B 0))(nth(base+3)xs(B 0))
  (nth(base+4)xs(B 0))(nth(base+5)xs(B 0))(nth(base+6)xs(B 0))(nth(base+7)xs(B 0))).
 - apply masked_decimal_value;exact N.
 - apply le64_packed.
 - exact N.
 - intro Low;replace base with(base+0)%nat by lia;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
 - intro Low;apply Digits;lia.
Qed.
Print Assumptions read_word_digits.
End AguaLFrontDecimalReadValue.
