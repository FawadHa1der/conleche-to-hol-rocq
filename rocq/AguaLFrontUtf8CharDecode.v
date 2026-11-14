(** The real word decoder returns the exact scalar branch result on the
    physical bounded input window, with every reached read justified. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8CharArithmetic AguaLFrontUtf8CharScalar.
Import ListNotations X64Words AguaL AguaLArenaHandleBitOps AguaLFrontInputSlice
  AguaLFrontUtf8CharModel AguaLFrontUtf8CharInput AguaLFrontUtf8CharArithmetic AguaLFrontUtf8CharScalar.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharDecode.
Definition charScalarWords result:=match result with None=>(W 0,W 0)|Some(cp,size)=>(W cp,W size)end.
Local Opaque word byte U W B UB add sub utf8InputByte.
Theorem utf8_char_scalar m index ending : U index<U ending ->
  U ending<=Z.of_nat(List.length(bytes m 243)) -> U ending+4<wordModulus ->
  utf8CharModel m index ending=charScalarWords(charScalar(frontRemaining m ending index)).
Proof.
  intros Order End Room.
  pose proof(front_remaining_length m ending index ltac:(lia)End)as Length.
  remember(frontRemaining m ending index)as input eqn:Input.
  assert(Reads:forall n,(n<=3)%nat -> (n<List.length input)%nat ->
    U(utf8InputByte m(add index(W(Z.of_nat n))))=Z.of_nat(nth n input 0%nat)).
  { intros n Offset Inside;subst input;apply utf8_char_input with(ending:=ending);assumption. }
  assert(Guard:forall n,(n<=3)%nat ->
    (U ending<=?U(add index(W(Z.of_nat n))))=Nat.leb(List.length input)n).
  { intros n Offset;subst input;apply utf8_char_guard;assumption. }
  assert(First:U(utf8InputByte m index)=Z.of_nat(nth 0 input 0%nat)).
  { subst input;apply utf8_char_input_first;lia. }
  destruct input as[|a rest];[cbn[length]in Length;lia|].
  cbn[nth]in First;unfold utf8CharModel,utf8BadWord.
  cbn zeta;rewrite ?utf8_char2_arithmetic,?utf8_char3_arithmetic,?utf8_char4_arithmetic.
  rewrite !utf8_char2_word,!utf8_char3_word,!utf8_char4_word.
  rewrite !word_constant_value by(unfold wordModulus;lia).
  rewrite First;cbn[charScalar].
  destruct(Z.of_nat a<?128)eqn:Ascii.
  - cbn[charScalarWords];f_equal;rewrite <-(W_U(utf8InputByte m index)),First;reflexivity.
  - destruct(Z.of_nat a<?194)eqn:Low;[reflexivity|].
    destruct(Z.of_nat a<?224)eqn:Two.
    + change(U ending<=?U(add index(W 1)))with(U ending<=?U(add index(W(Z.of_nat 1)))).
      rewrite(Guard 1%nat ltac:(lia));destruct rest as[|b rest];[reflexivity|].
      cbn[List.length Nat.leb].
      pose proof(Reads 1%nat ltac:(lia)ltac:(cbn[length];lia))as Read1;cbn[nth]in Read1;change(U(utf8InputByte m(add index(W 1)))=Z.of_nat b)in Read1.
      rewrite Read1;unfold badContinuation,value2;destruct((Z.of_nat b<?128)||(192<=?Z.of_nat b));reflexivity.
    + destruct(Z.of_nat a<?240)eqn:Three.
      * change(U ending<=?U(add index(W 2)))with(U ending<=?U(add index(W(Z.of_nat 2)))).
        rewrite(Guard 2%nat ltac:(lia));destruct rest as[|b rest];[reflexivity|];destruct rest as[|c rest];[reflexivity|].
        cbn[List.length Nat.leb].
        pose proof(Reads 1%nat ltac:(lia)ltac:(cbn[length];lia))as Read1;cbn[nth]in Read1;change(U(utf8InputByte m(add index(W 1)))=Z.of_nat b)in Read1.
        pose proof(Reads 2%nat ltac:(lia)ltac:(cbn[length];lia))as Read2;cbn[nth]in Read2;change(U(utf8InputByte m(add index(W 2)))=Z.of_nat c)in Read2.
        rewrite Read1,Read2;unfold badContinuation,value3.
        destruct(((Z.of_nat b<?128)||(192<=?Z.of_nat b))||((Z.of_nat c<?128)||(192<=?Z.of_nat c)));[reflexivity|].
        destruct(((Z.of_nat a mod 16)*4096+(Z.of_nat b mod 64)*64+Z.of_nat c mod 64<?2048)||
          ((55296<=?(Z.of_nat a mod 16)*4096+(Z.of_nat b mod 64)*64+Z.of_nat c mod 64)&&
          ((Z.of_nat a mod 16)*4096+(Z.of_nat b mod 64)*64+Z.of_nat c mod 64<?57344)));reflexivity.
      * destruct(Z.of_nat a<?245)eqn:Four;[|reflexivity].
        change(U ending<=?U(add index(W 3)))with(U ending<=?U(add index(W(Z.of_nat 3)))).
        rewrite(Guard 3%nat ltac:(lia));destruct rest as[|b rest];[reflexivity|];destruct rest as[|c rest];[reflexivity|];destruct rest as[|d rest];[reflexivity|].
        cbn[List.length Nat.leb].
        pose proof(Reads 1%nat ltac:(lia)ltac:(cbn[length];lia))as Read1;cbn[nth]in Read1;change(U(utf8InputByte m(add index(W 1)))=Z.of_nat b)in Read1.
        pose proof(Reads 2%nat ltac:(lia)ltac:(cbn[length];lia))as Read2;cbn[nth]in Read2;change(U(utf8InputByte m(add index(W 2)))=Z.of_nat c)in Read2.
        pose proof(Reads 3%nat ltac:(lia)ltac:(cbn[length];lia))as Read3;cbn[nth]in Read3;change(U(utf8InputByte m(add index(W 3)))=Z.of_nat d)in Read3.
        rewrite Read1,Read2,Read3;unfold badContinuation,value4.
        destruct(((Z.of_nat b<?128)||(192<=?Z.of_nat b))||(((Z.of_nat c<?128)||(192<=?Z.of_nat c))||((Z.of_nat d<?128)||(192<=?Z.of_nat d))));[reflexivity|].
        destruct(((Z.of_nat a mod 8)*262144+(Z.of_nat b mod 64)*4096+(Z.of_nat c mod 64)*64+Z.of_nat d mod 64<?65536)||
          (1114111<?(Z.of_nat a mod 8)*262144+(Z.of_nat b mod 64)*4096+(Z.of_nat c mod 64)*64+Z.of_nat d mod 64));reflexivity.
Qed.
Print Assumptions utf8_char_scalar.
End AguaLFrontUtf8CharDecode.
