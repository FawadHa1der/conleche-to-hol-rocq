(** The staged language finite-word SWAR operators execute exactly the
    modular arithmetic whose decimal value was proved in DecimalSwar. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps
  AguaLFrontDecimalLanes AguaLFrontDecimalSwar.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontDecimalLanes AguaLFrontDecimalSwar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDecimalWord.
Definition swar8Word x:=
 let a:=evalBin BAnd(evalBin BShr(evalBin BMul x(W 2561))(W 8))(W 71777214294589695)in
 let b:=evalBin BAnd(evalBin BShr(evalBin BMul a(W 6553601))(W 16))(W 281470681808895)in
 evalBin BShr(evalBin BMul b(W 42949672960001))(W 32).
Local Opaque U W word.
Lemma word_shift_right x k : 0<=k<64 -> U(evalBin BShr x(W k))=Z.shiftr(U x)k.
Proof.
 intro K;cbn[evalBin];rewrite(word_constant_value k)by(unfold wordModulus;lia).
 rewrite(Z.mod_small k 64)by exact K;rewrite U_W;apply Z.mod_small.
 rewrite Z.shiftr_div_pow2 by lia;pose proof(U_range x).
 assert(Power:0<2^k)by(apply Z.pow_pos_nonneg;lia).
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
Qed.
Lemma word_mask x mask : 0<=mask<wordModulus -> U(evalBin BAnd x(W mask))=Z.land(U x)mask.
Proof.
 intro Mask;cbn[evalBin];rewrite(word_constant_value mask Mask),U_W;apply Z.mod_small.
 apply(land_low(U x)mask 64);[lia|apply U_range].
Qed.
Lemma word_multiply x factor : 0<=factor<wordModulus ->
 U(evalBin BMul x(W factor))=(U x*factor)mod wordModulus.
Proof. intro Factor;cbn[evalBin];unfold mul;rewrite(word_constant_value factor Factor),U_W;reflexivity. Qed.
Theorem swar8_word x : U(swar8Word x)=swar8Z(U x).
Proof.
 unfold swar8Word,swar8Z;rewrite word_shift_right by lia.
 rewrite word_multiply by(unfold wordModulus;lia).
 rewrite word_mask by(unfold wordModulus;lia).
 rewrite word_shift_right by lia;rewrite word_multiply by(unfold wordModulus;lia).
 rewrite word_mask by(unfold wordModulus;lia).
 rewrite word_shift_right by lia;rewrite word_multiply by(unfold wordModulus;lia);reflexivity.
Qed.
Theorem swar8_word_digits x x0 x1 x2 x3 x4 x5 x6 x7 :
 U x=packed8 x0 x1 x2 x3 x4 x5 x6 x7 ->
 0<=x0<=9 -> 0<=x1<=9 -> 0<=x2<=9 -> 0<=x3<=9 ->
 0<=x4<=9 -> 0<=x5<=9 -> 0<=x6<=9 -> 0<=x7<=9 ->
 U(swar8Word x)=x0*10000000+x1*1000000+x2*100000+x3*10000+x4*1000+x5*100+x6*10+x7.
Proof. intro Packed;rewrite swar8_word,Packed;apply swar8_digits. Qed.
Print Assumptions swar8_word_digits.
End AguaLFrontDecimalWord.
