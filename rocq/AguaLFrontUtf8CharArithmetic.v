(** Arithmetic meaning of the actual decoder's word masks, shifts, and
    no-carry bit packing. This does not assume a library decoder result. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaLArenaHandleBitOps
  AguaLFrontHexPacking AguaLFrontUtf8CharModel.
Import X64Words X64CompilerBin AguaLArenaHandleBitOps AguaLFrontHexPacking AguaLFrontUtf8CharModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharArithmetic.
Local Opaque word byte U W B UB add sub.
Lemma utf8_mask3 c : U(utf8MaskWord c 7)=U c mod 8.
Proof. unfold utf8MaskWord;change 7 with(Z.ones 3);rewrite word_and_ones by(cbn;unfold wordModulus;lia);rewrite U_W;change(2^3)with 8;apply Z.mod_small;pose proof(Z.mod_pos_bound(U c)8 ltac:(lia));unfold wordModulus;lia. Qed.
Lemma utf8_mask4 c : U(utf8MaskWord c 15)=U c mod 16.
Proof. unfold utf8MaskWord;change 15 with(Z.ones 4);rewrite word_and_ones by(cbn;unfold wordModulus;lia);rewrite U_W;change(2^4)with 16;apply Z.mod_small;pose proof(Z.mod_pos_bound(U c)16 ltac:(lia));unfold wordModulus;lia. Qed.
Lemma utf8_mask5 c : U(utf8MaskWord c 31)=U c mod 32.
Proof. unfold utf8MaskWord;change 31 with(Z.ones 5);rewrite word_and_ones by(cbn;unfold wordModulus;lia);rewrite U_W;change(2^5)with 32;apply Z.mod_small;pose proof(Z.mod_pos_bound(U c)32 ltac:(lia));unfold wordModulus;lia. Qed.
Lemma utf8_mask6 c : U(utf8MaskWord c 63)=U c mod 64.
Proof. unfold utf8MaskWord;change 63 with(Z.ones 6);rewrite word_and_ones by(cbn;unfold wordModulus;lia);rewrite U_W;change(2^6)with 64;apply Z.mod_small;pose proof(Z.mod_pos_bound(U c)64 ltac:(lia));unfold wordModulus;lia. Qed.
Lemma utf8_shift_mask c mask radix amount : U(utf8MaskWord c mask)=U c mod radix ->
  0<radix -> 0<=amount<64 -> radix*2^amount<=wordModulus ->
  U(utf8ShiftWord c mask amount)=(U c mod radix)*2^amount.
Proof.
  intros Mask Radix Amount Fits;unfold utf8ShiftWord;rewrite front_shift_left;[rewrite Mask;reflexivity|exact Amount|].
  rewrite Mask;pose proof(Z.mod_pos_bound(U c)radix Radix);pose proof(Z.pow_pos_nonneg 2 amount ltac:(lia)ltac:(lia));nia.
Qed.
Theorem utf8_char2_arithmetic a b : U(utf8Char2Word a b)=(U a mod 32)*64+U b mod 64.
Proof.
  unfold utf8Char2Word.
  assert(A:U(utf8ShiftWord a 31 6)=(U a mod 32)*64).
  { apply utf8_shift_mask;[apply utf8_mask5|lia|lia|unfold wordModulus;lia]. }
  pose proof(Z.mod_pos_bound(U a)32 ltac:(lia))as AR;pose proof(Z.mod_pos_bound(U b)64 ltac:(lia))as BR.
  rewrite(front_or_arithmetic _ _ (U a mod 32)6)by(rewrite ?A,?utf8_mask6;unfold wordModulus;lia).
  rewrite A,utf8_mask6;reflexivity.
Qed.
Theorem utf8_char3_arithmetic a b c : U(utf8Char3Word a b c)=
  (U a mod 16)*4096+(U b mod 64)*64+U c mod 64.
Proof.
  unfold utf8Char3Word.
  assert(A:U(utf8ShiftWord a 15 12)=(U a mod 16)*4096).
  { apply utf8_shift_mask;[apply utf8_mask4|lia|lia|unfold wordModulus;lia]. }
  assert(BoundB:U(utf8ShiftWord b 63 6)=(U b mod 64)*64).
  { apply utf8_shift_mask;[apply utf8_mask6|lia|lia|unfold wordModulus;lia]. }
  pose proof(Z.mod_pos_bound(U a)16 ltac:(lia))as AR;pose proof(Z.mod_pos_bound(U b)64 ltac:(lia))as BR;
    pose proof(Z.mod_pos_bound(U c)64 ltac:(lia))as CR.
  assert(Inner:U(evalBin BOr(utf8ShiftWord a 15 12)(utf8ShiftWord b 63 6))=
    (U a mod 16)*4096+(U b mod 64)*64).
  { rewrite(front_or_arithmetic _ _ (U a mod 16)12)by(rewrite ?A,?BoundB;unfold wordModulus;lia).
    rewrite A,BoundB;reflexivity. }
  rewrite(front_or_arithmetic _ _ ((U a mod 16)*64+U b mod 64)6)
    by(rewrite ?Inner,?utf8_mask6;unfold wordModulus;lia).
  rewrite Inner,utf8_mask6;reflexivity.
Qed.
Theorem utf8_char4_arithmetic a b c d : U(utf8Char4Word a b c d)=
  (U a mod 8)*262144+(U b mod 64)*4096+(U c mod 64)*64+U d mod 64.
Proof.
  unfold utf8Char4Word.
  assert(A:U(utf8ShiftWord a 7 18)=(U a mod 8)*262144).
  { apply utf8_shift_mask;[apply utf8_mask3|lia|lia|unfold wordModulus;lia]. }
  assert(BoundB:U(utf8ShiftWord b 63 12)=(U b mod 64)*4096).
  { apply utf8_shift_mask;[apply utf8_mask6|lia|lia|unfold wordModulus;lia]. }
  assert(BoundC:U(utf8ShiftWord c 63 6)=(U c mod 64)*64).
  { apply utf8_shift_mask;[apply utf8_mask6|lia|lia|unfold wordModulus;lia]. }
  pose proof(Z.mod_pos_bound(U a)8 ltac:(lia))as AR;pose proof(Z.mod_pos_bound(U b)64 ltac:(lia))as BR;
    pose proof(Z.mod_pos_bound(U c)64 ltac:(lia))as CR;pose proof(Z.mod_pos_bound(U d)64 ltac:(lia))as DR.
  assert(Inner:U(evalBin BOr(utf8ShiftWord a 7 18)(utf8ShiftWord b 63 12))=
    (U a mod 8)*262144+(U b mod 64)*4096).
  { rewrite(front_or_arithmetic _ _ (U a mod 8)18)by(rewrite ?A,?BoundB;unfold wordModulus;lia).
    rewrite A,BoundB;reflexivity. }
  assert(Middle:U(evalBin BOr(evalBin BOr(utf8ShiftWord a 7 18)(utf8ShiftWord b 63 12))(utf8ShiftWord c 63 6))=
    (U a mod 8)*262144+(U b mod 64)*4096+(U c mod 64)*64).
  { rewrite(front_or_arithmetic _ _ ((U a mod 8)*64+U b mod 64)12)
      by(rewrite ?Inner,?BoundC;unfold wordModulus;lia).
    rewrite Inner,BoundC;reflexivity. }
  rewrite(front_or_arithmetic _ _ (((U a mod 8)*64+U b mod 64)*64+U c mod 64)6)
    by(rewrite ?Middle,?utf8_mask6;unfold wordModulus;lia).
  rewrite Middle,utf8_mask6;reflexivity.
Qed.
Lemma utf8_char2_word a b : utf8Char2Word a b=W((U a mod 32)*64+U b mod 64).
Proof. rewrite <-(W_U(utf8Char2Word a b)),utf8_char2_arithmetic;reflexivity. Qed.
Lemma utf8_char3_word a b c : utf8Char3Word a b c=W((U a mod 16)*4096+(U b mod 64)*64+U c mod 64).
Proof. rewrite <-(W_U(utf8Char3Word a b c)),utf8_char3_arithmetic;reflexivity. Qed.
Lemma utf8_char4_word a b c d : utf8Char4Word a b c d=W((U a mod 8)*262144+(U b mod 64)*4096+(U c mod 64)*64+U d mod 64).
Proof. rewrite <-(W_U(utf8Char4Word a b c d)),utf8_char4_arithmetic;reflexivity. Qed.
Print Assumptions utf8_char2_arithmetic.
Print Assumptions utf8_char3_arithmetic.
Print Assumptions utf8_char4_arithmetic.
End AguaLFrontUtf8CharArithmetic.
