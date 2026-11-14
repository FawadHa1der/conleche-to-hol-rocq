(** Physical full-input views for str_close. The only size condition is
    that the actual byte-array length fits the machine word. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayMemory AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontInputSlice AguaLFrontHasEscapeSlice AguaLFrontStrCloseCode.
Import X64Words AguaL AguaLArrayMemory AguaLArenaHandleBitOps AguaLFrontInputList
  AguaLFrontInputSlice AguaLFrontHasEscapeSlice AguaLFrontStrCloseCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontStrCloseInput.
Local Opaque word byte U W B UB add sub.
Lemma close_full_remaining m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  frontRemaining m(len8 m 243)index=skipn(Z.to_nat(U index))(frontInput m).
Proof.
  intro Size;unfold frontRemaining;rewrite input_length_word by exact Size;rewrite Nat2Z.id.
  rewrite firstn_all2 by(unfold frontInput;rewrite length_map;lia);reflexivity.
Qed.
Lemma close_full_slice m index : Z.of_nat(List.length(bytes m 243))<wordModulus ->
  frontSlice m(len8 m 243)index=skipn(Z.to_nat(U index))(bytes m 243).
Proof.
  intro Size;unfold frontSlice;rewrite input_length_word by exact Size.
  replace(U index)with(Z.of_nat(Z.to_nat(U index)))at 2 by(rewrite Z2Nat.id by apply(U_range _);reflexivity).
  rewrite skipZ_nat,firstn_all2;[reflexivity|].
  rewrite length_skipn;pose proof(U_range index);lia.
Qed.
Lemma close_byte_unsigned m index : U(strCloseByte m index)=
  Z.of_nat(nth(Z.to_nat(U index))(frontInput m)0%nat).
Proof.
  unfold strCloseByte;rewrite word_constant_value by(pose proof(UB_range(getD(B 0)(bytes m 243)(U index)));unfold wordModulus;lia).
  rewrite front_input_nth,Z2Nat.id by apply(U_range _);reflexivity.
Qed.
Print Assumptions close_byte_unsigned.
End AguaLFrontStrCloseInput.
