(** Exact surrogate-pair arithmetic of the physical escape decoder. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps
 AguaLFrontHexPacking AguaLFrontEscapeModel.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontHexPacking AguaLFrontEscapeModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontSurrogateArithmetic.
Local Opaque word U W add.
Lemma surrogate_mask value : U(evalBin BAnd value (W 1023))=U value mod 1024.
Proof.
 change 1023 with (Z.ones 10);rewrite word_and_ones by (cbn;unfold wordModulus;lia).
 rewrite U_W;change (2^10) with 1024;apply Z.mod_small.
 pose proof(Z.mod_pos_bound (U value) 1024 ltac:(lia));unfold wordModulus;lia.
Qed.
Theorem escape_pair_arithmetic high low : U(escapePairWord high low)=
 (U high mod 1024)*1024+(U low mod 1024)+65536.
Proof.
 pose proof(Z.mod_pos_bound (U high) 1024 ltac:(lia)) as High;
 pose proof(Z.mod_pos_bound (U low) 1024 ltac:(lia)) as Low.
 assert(Shift:U(evalBin BShl (evalBin BAnd high (W 1023))(W 10))=(U high mod 1024)*1024).
 { rewrite front_shift_left;rewrite ?surrogate_mask;cbn;unfold wordModulus;lia. }
 unfold escapePairWord;rewrite !add_unsigned,Shift,surrogate_mask.
 rewrite (word_constant_value 65536) by (unfold wordModulus;lia).
 rewrite (Z.mod_small ((U high mod 1024)*1024+(U low mod 1024)) wordModulus) by (unfold wordModulus;lia).
 apply Z.mod_small;unfold wordModulus;lia.
Qed.
Lemma escape_pair_range high low : 65536<=U(escapePairWord high low)<1114112.
Proof.
 rewrite escape_pair_arithmetic;pose proof(Z.mod_pos_bound (U high) 1024 ltac:(lia));
 pose proof(Z.mod_pos_bound (U low) 1024 ltac:(lia));lia.
Qed.
Print Assumptions escape_pair_arithmetic.
End AguaLFrontSurrogateArithmetic.
