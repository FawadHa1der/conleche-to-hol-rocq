(** Exact partial-word nibble mask used for the final one through eight
    digits. Earlier physical bytes are masked out, regardless of values. *)
From Stdlib Require Import ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLFrontDecimalLanes AguaLFrontDecimalSwar AguaLFrontDecimalWord.
Import X64Words X64CompilerBin AguaLFrontDecimalLanes AguaLFrontDecimalSwar AguaLFrontDecimalWord.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalMask.
Definition partialMask n:=evalBin BShl(W 1085102592571150095)
 (evalBin BShl(sub(W 7)(W(Z.of_nat(n-1))))(W 3)).
Definition maskLane n j:Z:=if Nat.leb(8-n)j then 15 else 0.
Definition maskedDigit n j b:Z:=if Nat.leb(8-n)j then UB b-48 else 0.
Lemma partial_mask_packed n : (1<=n<=8)%nat -> U(partialMask n)=
 packed8(maskLane n 0)(maskLane n 1)(maskLane n 2)(maskLane n 3)
 (maskLane n 4)(maskLane n 5)(maskLane n 6)(maskLane n 7).
Proof.
 intro N;destruct n as[|n];[lia|].
 do 7(destruct n as[|n];[vm_compute;reflexivity|]).
 assert(n=0)%nat by lia;subst n;vm_compute;reflexivity.
Qed.
Local Opaque U W B UB word byte.
Lemma mask_lane_range n j : 0<=maskLane n j<256.
Proof. unfold maskLane;destruct(Nat.leb(8-n)j);lia. Qed.
Lemma byte_low_digit b : 48<=UB b<=57 -> Z.land(UB b)15=UB b-48.
Proof.
 intro D;change 15 with(Z.ones 4);rewrite Z.land_ones by lia;change(2^4)with 16.
 replace(UB b)with(3*16+(UB b-48))at 1 by ring;rewrite Z.add_mod,Z.mod_mul by lia.
 rewrite Z.add_0_l,Z.mod_mod by lia;apply Z.mod_small;lia.
Qed.
Lemma masked_lane n j b : ((8-n<=j)%nat -> 48<=UB b<=57) ->
 Z.land(UB b)(maskLane n j)=maskedDigit n j b.
Proof.
 intro Digits;unfold maskLane,maskedDigit;destruct(Nat.leb(8-n)j)eqn:Selected.
 - apply Nat.leb_le in Selected;apply byte_low_digit,Digits,Selected.
 - apply Z.land_0_r.
Qed.
Lemma masked_digit_range n j b : ((8-n<=j)%nat -> 48<=UB b<=57) -> 0<=maskedDigit n j b<=9.
Proof. intro Digits;unfold maskedDigit;destruct(Nat.leb(8-n)j)eqn:Selected;[apply Nat.leb_le in Selected;specialize(Digits Selected);lia|lia]. Qed.
Theorem masked_word x n b0 b1 b2 b3 b4 b5 b6 b7 :
 U x=packed8(UB b0)(UB b1)(UB b2)(UB b3)(UB b4)(UB b5)(UB b6)(UB b7) ->
 (1<=n<=8)%nat ->
 ((8-n<=0)%nat -> 48<=UB b0<=57) -> ((8-n<=1)%nat -> 48<=UB b1<=57) ->
 ((8-n<=2)%nat -> 48<=UB b2<=57) -> ((8-n<=3)%nat -> 48<=UB b3<=57) ->
 ((8-n<=4)%nat -> 48<=UB b4<=57) -> ((8-n<=5)%nat -> 48<=UB b5<=57) ->
 ((8-n<=6)%nat -> 48<=UB b6<=57) -> ((8-n<=7)%nat -> 48<=UB b7<=57) ->
 U(evalBin BAnd x(partialMask n))=
 packed8(maskedDigit n 0 b0)(maskedDigit n 1 b1)(maskedDigit n 2 b2)(maskedDigit n 3 b3)
 (maskedDigit n 4 b4)(maskedDigit n 5 b5)(maskedDigit n 6 b6)(maskedDigit n 7 b7).
Proof.
 intros Packed N D0 D1 D2 D3 D4 D5 D6 D7.
 cbn[evalBin];rewrite U_W,Z.mod_small by(apply(land_low(U x)(U(partialMask n))64);[lia|apply U_range]).
 rewrite Packed,partial_mask_packed by exact N.
 rewrite packed8_and by(first[apply UB_range|apply mask_lane_range]).
 rewrite !masked_lane by assumption;reflexivity.
Qed.
Theorem masked_word_decimal x n b0 b1 b2 b3 b4 b5 b6 b7 :
 U x=packed8(UB b0)(UB b1)(UB b2)(UB b3)(UB b4)(UB b5)(UB b6)(UB b7) ->
 (1<=n<=8)%nat ->
 ((8-n<=0)%nat -> 48<=UB b0<=57) -> ((8-n<=1)%nat -> 48<=UB b1<=57) ->
 ((8-n<=2)%nat -> 48<=UB b2<=57) -> ((8-n<=3)%nat -> 48<=UB b3<=57) ->
 ((8-n<=4)%nat -> 48<=UB b4<=57) -> ((8-n<=5)%nat -> 48<=UB b5<=57) ->
 ((8-n<=6)%nat -> 48<=UB b6<=57) -> ((8-n<=7)%nat -> 48<=UB b7<=57) ->
 U(swar8Word(evalBin BAnd x(partialMask n)))=
 maskedDigit n 0 b0*10000000+maskedDigit n 1 b1*1000000+maskedDigit n 2 b2*100000+
 maskedDigit n 3 b3*10000+maskedDigit n 4 b4*1000+maskedDigit n 5 b5*100+maskedDigit n 6 b6*10+maskedDigit n 7 b7.
Proof.
 intros Packed N D0 D1 D2 D3 D4 D5 D6 D7;apply swar8_word_digits;
 first[apply(masked_word x n b0 b1 b2 b3 b4 b5 b6 b7);assumption|apply masked_digit_range;assumption].
Qed.
Print Assumptions masked_word_decimal.
End AguaLFrontDecimalMask.
